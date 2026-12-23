// Minimal browser host for the Loomis editor.
//
// This file owns only platform plumbing: one canvas WebGL2 context, the engine RHI's
// `loomis_gl_*` imports, lightweight forwarding of the retained RmlUi facade ABI into the
// Emscripten UI module on that same WebGL2 context, and event-driven rAF scheduling. All
// editor policy, document ownership, commands, undo history, and scene rendering live in
// the Zig runtime; all retained chrome lives in RmlUi.

(() => {
  "use strict";

  const canvas = document.getElementById("canvas");
  const status = document.getElementById("status");
  const decoder = new TextDecoder();
  const encoder = new TextEncoder();

  let gl = null;
  let rml = null;
  let luau = null;
  let luauHostPointer = 0;
  let wasm = null;
  let memory = null;
  let ready = false;
  let scheduled = false;
  let frames = 0;
  let lastFrameTime = 0;
  let frameTimeSamples = [];
  let frameTimeTotalMs = 0;
  let frameTimeCount = 0;
  let projectDirectoryHandle = null;
  let projectDirectoryName = "";
  let storedDirectoryHandle = null;
  let httpProjectBase = null;
  let projectSnapshots = new Map();
  let projectFileMap = new Map();
  let fallbackDirPromise = null;
  let fallbackInitialized = false;
  let fallbackActive = false;
  let clipboardCache = "";
  let clipboardWriteChain = Promise.resolve();
  let imeInput = null;
  let imeComposing = false;
  let imeJustEnded = false;
  let pasteInFlight = false;
  let dprMediaQuery = null;

  const KEY_BACKSPACE = 1;
  const KEY_TAB = 2;
  const KEY_ENTER = 3;
  const KEY_ESCAPE = 4;
  const KEY_LEFT = 5;
  const KEY_RIGHT = 6;
  const KEY_UP = 7;
  const KEY_DOWN = 8;
  const KEY_HOME = 9;
  const KEY_END = 10;
  const KEY_DELETE = 11;
  const KEY_LETTER_BASE = 32;

  const shaders = new Map();
  const programs = new Map();
  const vertexArrays = new Map();
  const buffers = new Map();
  const textures = new Map();
  const uniformLocations = new Map();
  let nextHandle = 1;

  function own(table, object) {
    const handle = nextHandle++;
    table.set(handle, object);
    return handle;
  }

  function get(table, handle, kind) {
    const object = table.get(handle);
    if (!object) throw new TypeError(`${kind} handle ${handle} is not valid`);
    return object;
  }

  function fatal(message) {
    status.textContent = message;
    console.error(message);
  }

  function bytes(pointer, length) {
    return new Uint8Array(memory.buffer, pointer, length);
  }

  function readEngineString(pointer, length) {
    if (!pointer || !length) return "";
    return decoder.decode(bytes(pointer, length));
  }

  function copyToRml(pointer, length) {
    if (!rml || !length) return 0;
    const buffer = rml._malloc(length);
    if (!buffer) return 0;
    rml.HEAPU8.set(bytes(pointer, length), buffer);
    return buffer;
  }

  function freeRml(pointer) {
    if (pointer) rml._free(pointer);
  }

  function withRmlString(pointer, length, call) {
    const buffer = copyToRml(pointer, length);
    try {
      return call(buffer, length);
    } finally {
      freeRml(buffer);
    }
  }

  function installClipboardBridge() {
    globalThis.__loomisClipboardGet = () => clipboardCache;
    globalThis.__loomisClipboardSet = (text) => {
      const value = String(text ?? "");
      clipboardCache = value;
      try {
        if (navigator.clipboard && navigator.clipboard.writeText) {
          clipboardWriteChain = clipboardWriteChain
            .then(() => navigator.clipboard.writeText(value))
            .catch(() => {});
        }
      } catch {
        // Clipboard API may be unavailable in non-secure contexts; the in-host cache still works.
      }
    };
  }
  installClipboardBridge();

  function shaderLog(shader) {
    return gl.getShaderInfoLog(shader) || "(no shader info log)";
  }

  function programLog(program) {
    return gl.getProgramInfoLog(program) || "(no program info log)";
  }

  // Behavior metadata and invocation values cross between the engine wasm memory and the
  // Luau wasm module. Both sides use the same fixed C ABI, but pointers are module-local, so
  // every string, option list, and parameter record is copied explicitly.
  const luauBehaviorScratch = new Map();

  function releaseLuauBehaviorScratch(context) {
    const entry = luauBehaviorScratch.get(context);
    if (!entry) return;
    if (wasm && wasm.loomis_free) wasm.loomis_free(entry.pointer, entry.size);
    luauBehaviorScratch.delete(context);
  }

  function readLuauBytes(pointer, length) {
    if (!luau || !pointer || !length) return new Uint8Array(0);
    return new Uint8Array(luau.HEAPU8.buffer, pointer, length).slice();
  }

  function engineBehaviorDeclaration(context, outPointer) {
    if (!luau || !wasm || !context || !outPointer) return 0;
    releaseLuauBehaviorScratch(context);
    const metaPointer = luau._malloc(32);
    if (!metaPointer) return 0;
    try {
      if (!luau._loomis_luau_context_get_behavior_declaration(context, metaPointer)) return 0;
      const source = new DataView(luau.HEAPU8.buffer);
      const readPointer = (offset) => source.getUint32(offset, true);
      const readLength = (offset) => source.getUint32(offset, true);
      const declaration = {
        name: readLuauBytes(readPointer(metaPointer), readLength(metaPointer + 4)),
        label: readLuauBytes(readPointer(metaPointer + 8), readLength(metaPointer + 12)),
        error: readLuauBytes(readPointer(metaPointer + 16), readLength(metaPointer + 20)),
        params: [],
      };
      const paramsPointer = readPointer(metaPointer + 24);
      const paramCount = readLength(metaPointer + 28);
      for (let index = 0; index < paramCount; index += 1) {
        const base = paramsPointer + index * 112;
        const optionsPointer = readPointer(base + 96);
        const optionLengthsPointer = readPointer(base + 100);
        const optionCount = readLength(base + 104);
        const options = [];
        for (let option = 0; option < optionCount; option += 1) {
          const textPointer = readPointer(optionsPointer + option * 4);
          const textLength = readLength(optionLengthsPointer + option * 4);
          options.push(readLuauBytes(textPointer, textLength));
        }
        declaration.params.push({
          name: readLuauBytes(readPointer(base), readLength(base + 4)),
          label: readLuauBytes(readPointer(base + 8), readLength(base + 12)),
          kind: source.getInt32(base + 16, true),
          hasDefault: source.getInt32(base + 20, true) !== 0,
          defaultKind: source.getInt32(base + 24, true),
          defaultNumber: source.getFloat64(base + 32, true),
          defaultBoolean: source.getInt32(base + 40, true) !== 0,
          defaultText: readLuauBytes(readPointer(base + 44), readLength(base + 48)),
          hasMin: source.getInt32(base + 52, true) !== 0,
          minValue: source.getFloat64(base + 56, true),
          hasMax: source.getInt32(base + 64, true) !== 0,
          maxValue: source.getFloat64(base + 72, true),
          hasStep: source.getInt32(base + 80, true) !== 0,
          stepValue: source.getFloat64(base + 88, true),
          options,
        });
      }

      // Pack the declaration, parameter records, option tables, and strings into one engine
      // allocation. The owner frees it on the next declaration query or context destroy.
      let cursor = 32 + declaration.params.length * 112;
      const align = (alignment) => {
        cursor = (cursor + alignment - 1) & ~(alignment - 1);
      };
      const optionLayouts = [];
      for (const param of declaration.params) {
        if (param.options.length === 0) {
          optionLayouts.push(null);
          continue;
        }
        align(4);
        const pointers = cursor;
        cursor += param.options.length * 4;
        align(4);
        const lengths = cursor;
        cursor += param.options.length * 4;
        optionLayouts.push({ pointers, lengths, stringOffsets: [] });
      }
      const placed = [];
      const place = (text) => {
        const bytes = text || new Uint8Array(0);
        const entry = { text: bytes, offset: cursor };
        cursor += bytes.length;
        placed.push(entry);
        return entry;
      };
      const name = place(declaration.name);
      const label = place(declaration.label);
      const error = place(declaration.error);
      for (const param of declaration.params) {
        param.namePlace = place(param.name);
        param.labelPlace = place(param.label);
        param.defaultPlace = place(param.defaultText);
      }
      for (let index = 0; index < declaration.params.length; index += 1) {
        const layout = optionLayouts[index];
        if (!layout) continue;
        for (const option of declaration.params[index].options) layout.stringOffsets.push(place(option));
      }

      const blockSize = Math.max(cursor, 1);
      const block = wasm.loomis_alloc(blockSize);
      if (!block) return 0;
      luauBehaviorScratch.set(context, { pointer: block, size: blockSize });
      for (const entry of placed) {
        if (entry.text.length > 0) {
          new Uint8Array(memory.buffer, block + entry.offset, entry.text.length).set(entry.text);
        }
      }
      const target = new DataView(memory.buffer);
      const stringPointer = (placed) => (placed.text.length > 0 ? block + placed.offset : 0);
      target.setUint32(outPointer, stringPointer(name), true);
      target.setUint32(outPointer + 4, name.text.length, true);
      target.setUint32(outPointer + 8, stringPointer(label), true);
      target.setUint32(outPointer + 12, label.text.length, true);
      target.setUint32(outPointer + 16, stringPointer(error), true);
      target.setUint32(outPointer + 20, error.text.length, true);
      target.setUint32(outPointer + 24, declaration.params.length > 0 ? block + 32 : 0, true);
      target.setUint32(outPointer + 28, declaration.params.length, true);

      for (let index = 0; index < declaration.params.length; index += 1) {
        const param = declaration.params[index];
        const base = block + 32 + index * 112;
        const layout = optionLayouts[index];
        target.setUint32(base, stringPointer(param.namePlace), true);
        target.setUint32(base + 4, param.name.length, true);
        target.setUint32(base + 8, stringPointer(param.labelPlace), true);
        target.setUint32(base + 12, param.label.length, true);
        target.setInt32(base + 16, param.kind, true);
        target.setInt32(base + 20, param.hasDefault ? 1 : 0, true);
        target.setInt32(base + 24, param.defaultKind, true);
        target.setFloat64(base + 32, param.defaultNumber, true);
        target.setInt32(base + 40, param.defaultBoolean ? 1 : 0, true);
        target.setUint32(base + 44, stringPointer(param.defaultPlace), true);
        target.setUint32(base + 48, param.defaultText.length, true);
        target.setInt32(base + 52, param.hasMin ? 1 : 0, true);
        target.setFloat64(base + 56, param.minValue, true);
        target.setInt32(base + 64, param.hasMax ? 1 : 0, true);
        target.setFloat64(base + 72, param.maxValue, true);
        target.setInt32(base + 80, param.hasStep ? 1 : 0, true);
        target.setFloat64(base + 88, param.stepValue, true);
        target.setUint32(base + 96, layout ? block + layout.pointers : 0, true);
        target.setUint32(base + 100, layout ? block + layout.lengths : 0, true);
        target.setUint32(base + 104, param.options.length, true);
        if (layout) {
          for (let option = 0; option < param.options.length; option += 1) {
            const placed = layout.stringOffsets[option];
            target.setUint32(block + layout.pointers + option * 4, stringPointer(placed), true);
            target.setUint32(block + layout.lengths + option * 4, placed.text.length, true);
          }
        }
      }
      return 1;
    } finally {
      luau._free(metaPointer);
    }
  }

  function invokeLuauBehavior(context, entity, hook, dt, valuesPointer, valueCount, errorPointer, errorCapacity) {
    if (!luau || !wasm || !context) return -1;
    const count = Math.max(valueCount, 0);
    const valuesInLuau = count > 0 ? luau._malloc(count * 40) : 0;
    const allocatedStrings = [];
    const capacity = Math.max(errorCapacity, 256);
    const errorInLuau = luau._malloc(capacity);
    if ((count > 0 && !valuesInLuau) || !errorInLuau) {
      if (valuesInLuau) luau._free(valuesInLuau);
      if (errorInLuau) luau._free(errorInLuau);
      return -1;
    }
    try {
      const source = new DataView(memory.buffer);
      const target = new DataView(luau.HEAPU8.buffer);
      for (let index = 0; index < count; index += 1) {
        const input = valuesPointer + index * 40;
        const output = valuesInLuau + index * 40;
        const namePointer = source.getUint32(input, true);
        const nameLength = source.getUint32(input + 4, true);
        const textPointer = source.getUint32(input + 28, true);
        const textLength = source.getUint32(input + 32, true);
        const name = readEngineBytes(namePointer, nameLength);
        const text = readEngineBytes(textPointer, textLength);
        const nameInLuau = name.length > 0 ? luau._malloc(name.length) : 0;
        const textInLuau = text.length > 0 ? luau._malloc(text.length) : 0;
        if ((name.length > 0 && !nameInLuau) || (text.length > 0 && !textInLuau)) {
          if (nameInLuau) luau._free(nameInLuau);
          if (textInLuau) luau._free(textInLuau);
          return -1;
        }
        if (nameInLuau) {
          luau.HEAPU8.set(name, nameInLuau);
          allocatedStrings.push(nameInLuau);
        }
        if (textInLuau) {
          luau.HEAPU8.set(text, textInLuau);
          allocatedStrings.push(textInLuau);
        }
        target.setUint32(output, nameInLuau, true);
        target.setUint32(output + 4, name.length, true);
        target.setInt32(output + 8, source.getInt32(input + 8, true), true);
        target.setFloat64(output + 16, source.getFloat64(input + 16, true), true);
        target.setInt32(output + 24, source.getInt32(input + 24, true), true);
        target.setUint32(output + 28, textInLuau, true);
        target.setUint32(output + 32, text.length, true);
      }
      const status = luau._loomis_luau_context_invoke_behavior(
        context,
        entity,
        hook,
        dt,
        valuesInLuau,
        count,
        errorInLuau,
        capacity,
      );
      if (errorPointer && errorCapacity > 0) {
        let end = 0;
        while (end < capacity && luau.HEAPU8[errorInLuau + end] !== 0) end += 1;
        const max = Math.min(end, errorCapacity - 1);
        if (max > 0) new Uint8Array(memory.buffer, errorPointer, max).set(luau.HEAPU8.subarray(errorInLuau, errorInLuau + max));
        new Uint8Array(memory.buffer, errorPointer + max, 1)[0] = 0;
      }
      return status;
    } finally {
      for (const pointer of allocatedStrings) luau._free(pointer);
      if (valuesInLuau) luau._free(valuesInLuau);
      luau._free(errorInLuau);
    }
  }

  function readEngineBytes(pointer, length) {
    if (!pointer || !length) return new Uint8Array(0);
    return new Uint8Array(memory.buffer, pointer, length).slice();
  }

  // Engine RHI imports plus RmlUi facade forwarding. The facade accepts (pointer, length)
  // strings; crossing between the two wasm memories copies exact bytes only.
  const imports = {
    loomis_log(pointer, length) {
      fatal(decoder.decode(bytes(pointer, length)));
    },

    loomis_gl_clear(r, g, b, a) {
      gl.clearColor(r, g, b, a);
      gl.clear(gl.COLOR_BUFFER_BIT);
    },

    loomis_gl_viewport(width, height) {
      gl.viewport(0, 0, width, height);
    },

    loomis_gl_set_viewport(x, y, width, height) {
      gl.viewport(x, y, width, height);
    },

    loomis_gl_create_shader(kind) {
      const shader = gl.createShader(kind === 0 ? gl.VERTEX_SHADER : gl.FRAGMENT_SHADER);
      if (!shader) throw new Error(`could not create shader for kind ${kind}`);
      return own(shaders, shader);
    },

    loomis_gl_shader_source(handle, pointer, length) {
      gl.shaderSource(get(shaders, handle, "shader"), decoder.decode(bytes(pointer, length)));
    },

    loomis_gl_compile_shader(handle) {
      gl.compileShader(get(shaders, handle, "shader"));
    },

    loomis_gl_shader_compiled(handle) {
      const shader = get(shaders, handle, "shader");
      const ok = gl.getShaderParameter(shader, gl.COMPILE_STATUS);
      if (!ok) console.error(shaderLog(shader));
      return ok ? 1 : 0;
    },

    loomis_gl_create_program() {
      const program = gl.createProgram();
      if (!program) throw new Error("could not create shader program");
      return own(programs, program);
    },

    loomis_gl_attach_shader(programHandle, shaderHandle) {
      gl.attachShader(
        get(programs, programHandle, "program"),
        get(shaders, shaderHandle, "shader"),
      );
    },

    loomis_gl_link_program(handle) {
      gl.linkProgram(get(programs, handle, "program"));
    },

    loomis_gl_program_linked(handle) {
      const program = get(programs, handle, "program");
      const ok = gl.getProgramParameter(program, gl.LINK_STATUS);
      if (!ok) console.error(programLog(program));
      return ok ? 1 : 0;
    },

    loomis_gl_use_program(handle) {
      gl.useProgram(get(programs, handle, "program"));
    },

    loomis_gl_get_uniform(programHandle, pointer, length) {
      const program = get(programs, programHandle, "program");
      const location = gl.getUniformLocation(program, decoder.decode(bytes(pointer, length)));
      return location === null ? -1 : own(uniformLocations, location);
    },

    loomis_gl_uniform_1i(locationHandle, value) {
      gl.uniform1i(get(uniformLocations, locationHandle, "uniform"), value);
    },

    loomis_gl_uniform_2f(locationHandle, x, y) {
      gl.uniform2f(get(uniformLocations, locationHandle, "uniform"), x, y);
    },

    loomis_gl_uniform_mat4(locationHandle, pointer) {
      const matrix = new Float32Array(memory.buffer, pointer, 16);
      gl.uniformMatrix4fv(get(uniformLocations, locationHandle, "uniform"), false, matrix);
    },

    loomis_gl_uniform_1f(locationHandle, value) {
      gl.uniform1f(get(uniformLocations, locationHandle, "uniform"), value);
    },

    loomis_gl_uniform_3f(locationHandle, x, y, z) {
      gl.uniform3f(get(uniformLocations, locationHandle, "uniform"), x, y, z);
    },

    loomis_gl_uniform_4f(locationHandle, x, y, z, w) {
      gl.uniform4f(get(uniformLocations, locationHandle, "uniform"), x, y, z, w);
    },

    loomis_gl_create_vertex_array() {
      const vertexArray = gl.createVertexArray();
      if (!vertexArray) throw new Error("could not create vertex array");
      return own(vertexArrays, vertexArray);
    },

    loomis_gl_delete_vertex_array(handle) {
      if (!vertexArrays.has(handle)) return;
      gl.deleteVertexArray(vertexArrays.get(handle));
      vertexArrays.delete(handle);
    },

    loomis_gl_bind_vertex_array(handle) {
      gl.bindVertexArray(get(vertexArrays, handle, "vertex array"));
    },

    loomis_gl_create_buffer() {
      const buffer = gl.createBuffer();
      if (!buffer) throw new Error("could not create buffer");
      return own(buffers, buffer);
    },

    loomis_gl_delete_buffer(handle) {
      if (!buffers.has(handle)) return;
      gl.deleteBuffer(buffers.get(handle));
      buffers.delete(handle);
    },

    loomis_gl_bind_array_buffer(handle) {
      gl.bindBuffer(gl.ARRAY_BUFFER, get(buffers, handle, "buffer"));
    },

    loomis_gl_upload_array_buffer(pointer, length) {
      gl.bufferData(gl.ARRAY_BUFFER, bytes(pointer, length), gl.DYNAMIC_DRAW);
    },

    loomis_gl_bind_element_array_buffer(handle) {
      gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, get(buffers, handle, "buffer"));
    },

    loomis_gl_upload_element_buffer(pointer, length) {
      gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, bytes(pointer, length), gl.STATIC_DRAW);
    },

    loomis_gl_enable_attribute(index) {
      gl.enableVertexAttribArray(index);
    },

    loomis_gl_set_attribute(index, componentCount, strideBytes, offsetBytes) {
      gl.vertexAttribPointer(index, componentCount, gl.FLOAT, false, strideBytes, offsetBytes);
    },

    loomis_gl_create_texture() {
      const texture = gl.createTexture();
      if (!texture) throw new Error("could not create texture");
      return own(textures, texture);
    },

    loomis_gl_bind_texture_2d(handle) {
      gl.bindTexture(gl.TEXTURE_2D, get(textures, handle, "texture"));
    },

    loomis_gl_upload_rgba_texture(width, height, pointer) {
      gl.texImage2D(
        gl.TEXTURE_2D,
        0,
        gl.RGBA,
        width,
        height,
        0,
        gl.RGBA,
        gl.UNSIGNED_BYTE,
        bytes(pointer, width * height * 4),
      );
    },

    loomis_gl_texture_nearest_clamp() {
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
    },

    loomis_gl_active_texture_zero() {
      gl.activeTexture(gl.TEXTURE0);
    },

    loomis_gl_enable_blend() {
      gl.enable(gl.BLEND);
      gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA);
    },

    loomis_gl_enable_depth() {
      gl.enable(gl.DEPTH_TEST);
      gl.depthFunc(gl.LEQUAL);
    },

    loomis_gl_disable_depth() {
      gl.disable(gl.DEPTH_TEST);
    },

    loomis_gl_clear_depth() {
      gl.clearDepth(1.0);
      gl.clear(gl.DEPTH_BUFFER_BIT);
    },

    loomis_gl_draw_triangles(first, count) {
      gl.drawArrays(gl.TRIANGLES, first, count);
    },

    loomis_gl_draw_elements_triangles(count) {
      gl.drawElements(gl.TRIANGLES, count, gl.UNSIGNED_INT, 0);
    },

    // ---- Retained RmlUi facade forwarding ----

    loomis_ui_init_memory(width, height, fontPointer, fontLength) {
      const fontInUi = copyToRml(fontPointer, fontLength);
      try {
        return rml._loomis_ui_init_memory(width, height, fontInUi, fontLength);
      } finally {
        freeRml(fontInUi);
      }
    },

    loomis_ui_shutdown() {
      if (rml) rml._loomis_ui_shutdown();
    },

    loomis_ui_resize(width, height) {
      rml._loomis_ui_resize(width, height);
    },

    loomis_ui_set_dp_ratio(ratio) {
      rml._loomis_ui_set_dp_ratio(ratio);
    },

    loomis_ui_is_dirty() {
      return rml._loomis_ui_is_dirty();
    },

    loomis_ui_invalidate() {
      rml._loomis_ui_invalidate();
    },

    loomis_ui_frame() {
      return rml._loomis_ui_frame();
    },

    loomis_ui_pointer_move(x, y) {
      rml._loomis_ui_pointer_move(x, y);
    },

    loomis_ui_pointer_down(x, y, button) {
      rml._loomis_ui_pointer_down(x, y, button);
    },

    loomis_ui_pointer_up(x, y, button) {
      rml._loomis_ui_pointer_up(x, y, button);
    },

    loomis_ui_pointer_leave() {
      rml._loomis_ui_pointer_leave();
    },

    loomis_ui_touch_scroll_begin(x, y) {
      return rml._loomis_ui_touch_scroll_begin(x, y);
    },

    loomis_ui_touch_scroll_by(deltaY) {
      rml._loomis_ui_touch_scroll_by(deltaY);
    },

    loomis_ui_touch_scroll_end() {
      rml._loomis_ui_touch_scroll_end();
    },

    loomis_ui_wheel(dx, dy) {
      rml._loomis_ui_wheel(dx, dy);
    },

    loomis_ui_key_down(key, modifiers) {
      rml._loomis_ui_key_down(key, modifiers);
    },

    loomis_ui_key_up(key, modifiers) {
      rml._loomis_ui_key_up(key, modifiers);
    },

    loomis_ui_text_input_codepoint(codepoint) {
      rml._loomis_ui_text_input_codepoint(codepoint);
    },

    loomis_ui_copy_clipboard(pointer, length) {
      return withRmlString(pointer, length, (buffer, len) => rml._loomis_ui_copy_clipboard(buffer, len));
    },

    loomis_ui_text_input_active() {
      return rml._loomis_ui_text_input_active();
    },

    loomis_ui_ime_begin() {
      rml._loomis_ui_ime_begin();
    },

    loomis_ui_ime_update(pointer, length) {
      withRmlString(pointer, length, (buffer, len) => rml._loomis_ui_ime_update(buffer, len));
    },

    loomis_ui_ime_commit(pointer, length) {
      withRmlString(pointer, length, (buffer, len) => rml._loomis_ui_ime_commit(buffer, len));
    },

    loomis_ui_ime_cancel() {
      rml._loomis_ui_ime_cancel();
    },

    loomis_ui_text_editing_utf8(pointer, length, cursorStart, cursorLength) {
      withRmlString(pointer, length, (buffer, len) =>
        rml._loomis_ui_text_editing_utf8(buffer, len, cursorStart, cursorLength),
      );
    },

    loomis_ui_set_header(projectPointer, projectLength, scenePointer, sceneLength, playing, dirty, canUndo, canRedo) {
      const project = copyToRml(projectPointer, projectLength);
      const scene = copyToRml(scenePointer, sceneLength);
      try {
        rml._loomis_ui_set_header(project, projectLength, scene, sceneLength, playing, dirty, canUndo, canRedo);
      } finally {
        freeRml(project);
        freeRml(scene);
      }
    },

    loomis_ui_set_play_state(playing, paused, speed) {
      rml._loomis_ui_set_play_state(playing, paused, speed);
    },

    loomis_ui_set_status(pointer, length) {
      withRmlString(pointer, length, (buffer, len) => rml._loomis_ui_set_status(buffer, len));
    },

    loomis_ui_set_profiler(pointer, length) {
      withRmlString(pointer, length, (buffer, len) => rml._loomis_ui_set_profiler(buffer, len));
    },

    loomis_ui_set_layout(tool, gizmo, panel, mobilePanel, drawerOpen, mobile) {
      rml._loomis_ui_set_layout(tool, gizmo, panel, mobilePanel, drawerOpen, mobile);
    },

    loomis_ui_set_panel_layout(leftWidth, rightWidth, sideDock) {
      rml._loomis_ui_set_panel_layout(leftWidth, rightWidth, sideDock);
    },

    loomis_ui_set_terrain(visible, amplitude, frequency, baseHeight, seed, viewRadius, chunkSize, editX, editZ, editDelta) {
      rml._loomis_ui_set_terrain(visible, amplitude, frequency, baseHeight, seed, viewRadius, chunkSize, editX, editZ, editDelta);
    },

    loomis_ui_set_sdf(
      visible,
      baseShape,
      baseSize,
      baseX,
      baseY,
      baseZ,
      operandShape,
      operandOp,
      operandSize,
      operandX,
      operandY,
      operandZ,
      cellSize,
      viewRadius,
      chunkCells,
      sharpEdges,
      baseSecondary,
      operandSecondary,
      editActive,
      editOp,
      editShape,
      editSize,
      editSecondary,
      editX,
      editY,
      editZ,
    ) {
      rml._loomis_ui_set_sdf(
        visible,
        baseShape,
        baseSize,
        baseX,
        baseY,
        baseZ,
        operandShape,
        operandOp,
        operandSize,
        operandX,
        operandY,
        operandZ,
        cellSize,
        viewRadius,
        chunkCells,
        sharpEdges,
        baseSecondary,
        operandSecondary,
        editActive,
        editOp,
        editShape,
        editSize,
        editSecondary,
        editX,
        editY,
        editZ,
      );
    },

    loomis_ui_set_voxel(visible, shape, size, cx, cy, cz, voxelSize, viewRadius, chunkVoxels, greedy, editActive, editX, editY, editZ, editSolid, editMaterial) {
      rml._loomis_ui_set_voxel(visible, shape, size, cx, cy, cz, voxelSize, viewRadius, chunkVoxels, greedy, editActive, editX, editY, editZ, editSolid, editMaterial);
    },

    loomis_ui_set_tilemap(visible, dualGrid, tileSize, atlasCols, atlasRows) {
      rml._loomis_ui_set_tilemap(visible, dualGrid, tileSize, atlasCols, atlasRows);
    },

    loomis_ui_set_tile_authoring(activeLayer, layerCount, paletteTile, pointer, length) {
      withRmlString(pointer, length, (buffer, len) => {
        rml._loomis_ui_set_tile_authoring(activeLayer, layerCount, paletteTile, buffer, len);
      });
    },

    loomis_ui_set_tileset_slice(tileWidth, tileHeight, margin, spacing) {
      rml._loomis_ui_set_tileset_slice(tileWidth, tileHeight, margin, spacing);
    },

    loomis_ui_set_atlas_image(rgbaPtr, width, height, tileWidth, tileHeight, margin, spacing, tileCount, keyPtr, keyLen) {
      const byteCount = (rgbaPtr && width > 0 && height > 0) ? width * height * 4 : 0;
      const rgbaBuffer = byteCount > 0 ? copyToRml(rgbaPtr, byteCount) : 0;
      const keyBuffer = keyLen > 0 ? copyToRml(keyPtr, keyLen) : 0;
      try {
        rml._loomis_ui_set_atlas_image(
          rgbaBuffer,
          width,
          height,
          tileWidth,
          tileHeight,
          margin,
          spacing,
          tileCount,
          keyBuffer,
          keyLen,
        );
      } finally {
        if (rgbaBuffer) freeRml(rgbaBuffer);
        if (keyBuffer) freeRml(keyBuffer);
      }
    },

    loomis_ui_set_auto_tile_state(activeSetPtr, activeSetLen, slotsPtr, isAutoLayer, setNamesPtr, setNamesLen, setCount) {
      const activeBuf = activeSetLen > 0 ? copyToRml(activeSetPtr, activeSetLen) : 0;
      const slotsBuf = slotsPtr ? copyToRml(slotsPtr, 16 * 4) : 0;
      const namesBuf = setNamesLen > 0 ? copyToRml(setNamesPtr, setNamesLen) : 0;
      try {
        rml._loomis_ui_set_auto_tile_state(
          activeBuf,
          activeSetLen,
          slotsBuf,
          isAutoLayer,
          namesBuf,
          setNamesLen,
          setCount,
        );
      } finally {
        if (activeBuf) freeRml(activeBuf);
        if (slotsBuf) freeRml(slotsBuf);
        if (namesBuf) freeRml(namesBuf);
      }
    },

    loomis_ui_clear_nodes() {
      rml._loomis_ui_clear_nodes();
    },

    loomis_ui_add_node(pointer, length, kind, depth, selected) {
      withRmlString(pointer, length, (buffer, len) => rml._loomis_ui_add_node(buffer, len, kind, depth, selected));
    },

    loomis_ui_commit_nodes() {
      rml._loomis_ui_commit_nodes();
    },

    loomis_ui_set_selection(namePointer, nameLength, x, y, z, yaw, sx, sy, sz, visible, scriptPointer, scriptLength) {
      const name = copyToRml(namePointer, nameLength);
      const script = copyToRml(scriptPointer, scriptLength);
      try {
        rml._loomis_ui_set_selection(name, nameLength, x, y, z, yaw, sx, sy, sz, visible, script, scriptLength);
      } finally {
        freeRml(name);
        freeRml(script);
      }
    },

    loomis_ui_set_reference(pointer, length, opacity, visible) {
      withRmlString(pointer, length, (buffer, len) => rml._loomis_ui_set_reference(buffer, len, opacity, visible));
    },

    loomis_ui_clear_definitions() {
      rml._loomis_ui_clear_definitions();
    },

    loomis_ui_add_definition(namePointer, nameLength, summaryPointer, summaryLength) {
      const name = copyToRml(namePointer, nameLength);
      const summary = copyToRml(summaryPointer, summaryLength);
      try {
        rml._loomis_ui_add_definition(name, nameLength, summary, summaryLength);
      } finally {
        freeRml(name);
        freeRml(summary);
      }
    },

    loomis_ui_commit_definitions() {
      rml._loomis_ui_commit_definitions();
    },

    loomis_ui_clear_model_params() {
      rml._loomis_ui_clear_model_params();
    },

    loomis_ui_add_model_param(namePointer, nameLength, kind, valuePointer, valueLength) {
      withRmlString(namePointer, nameLength, (nameBuffer, nameLen) => {
        withRmlString(valuePointer, valueLength, (valueBuffer, valueLen) => {
          rml._loomis_ui_add_model_param(nameBuffer, nameLen, kind, valueBuffer, valueLen);
        });
      });
    },

    loomis_ui_commit_model_params() {
      rml._loomis_ui_commit_model_params();
    },

    loomis_ui_clear_authoring_components() {
      rml._loomis_ui_clear_authoring_components();
    },

    loomis_ui_add_available_component(schemaIndex, namePointer, nameLength, labelPointer, labelLength, categoryPointer, categoryLength) {
      const name = copyToRml(namePointer, nameLength);
      const label = copyToRml(labelPointer, labelLength);
      const category = copyToRml(categoryPointer, categoryLength);
      try {
        rml._loomis_ui_add_available_component(schemaIndex, name, nameLength, label, labelLength, category, categoryLength);
      } finally {
        freeRml(name);
        freeRml(label);
        freeRml(category);
      }
    },

    loomis_ui_add_authoring_component(schemaIndex, namePointer, nameLength, labelPointer, labelLength, removable, reasonPointer, reasonLength) {
      const name = copyToRml(namePointer, nameLength);
      const label = copyToRml(labelPointer, labelLength);
      const reason = copyToRml(reasonPointer, reasonLength);
      try {
        rml._loomis_ui_add_authoring_component(schemaIndex, name, nameLength, label, labelLength, removable, reason, reasonLength);
      } finally {
        freeRml(name);
        freeRml(label);
        freeRml(reason);
      }
    },

    loomis_ui_add_authoring_field(componentIndex, fieldIndex, kind, labelPointer, labelLength, valuePointer, valueLength, overridden, canReset, resetClears) {
      const label = copyToRml(labelPointer, labelLength);
      const value = copyToRml(valuePointer, valueLength);
      try {
        rml._loomis_ui_add_authoring_field(componentIndex, fieldIndex, kind, label, labelLength, value, valueLength, overridden, canReset, resetClears);
      } finally {
        freeRml(label);
        freeRml(value);
      }
    },

    loomis_ui_commit_authoring_components(hasSelection) {
      rml._loomis_ui_commit_authoring_components(hasSelection);
    },

    loomis_ui_set_model(hasModel, namePointer, nameLength, width, height, depth, infoPointer, infoLength, overridesPointer, overridesLength) {
      const name = copyToRml(namePointer, nameLength);
      const info = copyToRml(infoPointer, infoLength);
      const overrides = copyToRml(overridesPointer, overridesLength);
      try {
        rml._loomis_ui_set_model(hasModel, name, nameLength, width, height, depth, info, infoLength, overrides, overridesLength);
      } finally {
        freeRml(name);
        freeRml(info);
        freeRml(overrides);
      }
    },

    loomis_ui_clear_scenes() {
      rml._loomis_ui_clear_scenes();
    },

    loomis_ui_add_scene(namePointer, nameLength, pathPointer, pathLength, active, dirty) {
      const name = copyToRml(namePointer, nameLength);
      const path = copyToRml(pathPointer, pathLength);
      try {
        rml._loomis_ui_add_scene(name, nameLength, path, pathLength, active, dirty);
      } finally {
        freeRml(name);
        freeRml(path);
      }
    },

    loomis_ui_commit_scenes() {
      rml._loomis_ui_commit_scenes();
    },

    loomis_ui_clear_scripts() {
      rml._loomis_ui_clear_scripts();
    },

    loomis_ui_add_script(namePointer, nameLength, pathPointer, pathLength, ok, selected) {
      const name = copyToRml(namePointer, nameLength);
      const path = copyToRml(pathPointer, pathLength);
      try {
        rml._loomis_ui_add_script(name, nameLength, path, pathLength, ok, selected);
      } finally {
        freeRml(name);
        freeRml(path);
      }
    },

    loomis_ui_commit_scripts() {
      rml._loomis_ui_commit_scripts();
    },

    loomis_ui_set_script_details(
      namePointer, nameLength,
      pathPointer, pathLength,
      ok,
      sourcePointer, sourceLength,
      diagnosticPointer, diagnosticLength,
      typingPointer, typingLength,
    ) {
      const name = copyToRml(namePointer, nameLength);
      const scriptPath = copyToRml(pathPointer, pathLength);
      const source = copyToRml(sourcePointer, sourceLength);
      const diagnostic = copyToRml(diagnosticPointer, diagnosticLength);
      const typing = copyToRml(typingPointer, typingLength);
      try {
        rml._loomis_ui_set_script_details(
          name, nameLength,
          scriptPath, pathLength,
          ok,
          source, sourceLength,
          diagnostic, diagnosticLength,
          typing, typingLength,
        );
      } finally {
        freeRml(name);
        freeRml(scriptPath);
        freeRml(source);
        freeRml(diagnostic);
        freeRml(typing);
      }
    },

    loomis_ui_viewport_rect(outX, outY, outWidth, outHeight) {
      const buffer = rml._malloc(16);
      try {
        rml._loomis_ui_viewport_rect(buffer, buffer + 4, buffer + 8, buffer + 12);
        const values = new Int32Array(rml.HEAP32.buffer, buffer, 4);
        new Int32Array(memory.buffer, outX, 1)[0] = values[0];
        new Int32Array(memory.buffer, outY, 1)[0] = values[1];
        new Int32Array(memory.buffer, outWidth, 1)[0] = values[2];
        new Int32Array(memory.buffer, outHeight, 1)[0] = values[3];
      } finally {
        rml._free(buffer);
      }
    },

    loomis_ui_element_rect(pointer, length, outX, outY, outWidth, outHeight) {
      return withRmlString(pointer, length, (buffer, len) => {
        const out = rml._malloc(16);
        if (!out) return 0;
        try {
          const ok = rml._loomis_ui_element_rect(buffer, len, out, out + 4, out + 8, out + 12);
          if (!ok) return 0;
          const values = new Int32Array(rml.HEAP32.buffer, out, 4);
          new Int32Array(memory.buffer, outX, 1)[0] = values[0];
          new Int32Array(memory.buffer, outY, 1)[0] = values[1];
          new Int32Array(memory.buffer, outWidth, 1)[0] = values[2];
          new Int32Array(memory.buffer, outHeight, 1)[0] = values[3];
          return 1;
        } finally {
          rml._free(out);
        }
      });
    },

    loomis_ui_element_child_count(pointer, length) {
      return withRmlString(pointer, length, (buffer, len) => rml._loomis_ui_element_child_count(buffer, len));
    },

    loomis_ui_scroll_element_into_view(pointer, length) {
      return withRmlString(pointer, length, (buffer, len) => rml._loomis_ui_scroll_element_into_view(buffer, len) ? 1 : 0);
    },

    loomis_ui_poll_command() {
      return rml._loomis_ui_poll_command();
    },

    loomis_ui_command_index() {
      return rml._loomis_ui_command_index();
    },

    loomis_ui_command_flag() {
      return rml._loomis_ui_command_flag();
    },

    loomis_ui_command_value(index) {
      return rml._loomis_ui_command_value(index);
    },

    loomis_ui_command_text_copy(out, capacity) {
      if (!out || capacity <= 0) return 0;
      const buffer = rml._malloc(capacity);
      try {
        const length = rml._loomis_ui_command_text_copy(buffer, capacity);
        if (length > 0) {
          new Uint8Array(memory.buffer, out, length).set(
            new Uint8Array(rml.HEAPU8.buffer, buffer, length),
          );
        }
        return length;
      } finally {
        rml._free(buffer);
      }
    },
    // Typed proxy to the Emscripten-build Luau VM module. Engine callbacks call back into
    // exported Zig functions directly with numbers; no JSON is involved.
    loomis_luau_context_create(_hostPointer, namePointer, nameLength, sourcePointer, sourceLength, _errorPointer, _errorCapacity) {
      if (!luau) return 0;
      const name = nameLength > 0 ? new Uint8Array(memory.buffer, namePointer, nameLength) : new Uint8Array(0);
      const source = new Uint8Array(memory.buffer, sourcePointer, sourceLength);
      const nameInLuau = luau._malloc(nameLength + 1);
      const sourceInLuau = luau._malloc(sourceLength);
      const errorInLuau = luau._malloc(512);
      if (!nameInLuau || !sourceInLuau || !errorInLuau) {
        if (nameInLuau) luau._free(nameInLuau);
        if (sourceInLuau) luau._free(sourceInLuau);
        if (errorInLuau) luau._free(errorInLuau);
        return 0;
      }
      if (nameLength > 0) luau.HEAPU8.set(name, nameInLuau);
      luau.HEAPU8[nameInLuau + nameLength] = 0;
      luau.HEAPU8.set(source, sourceInLuau);
      let context = 0;
      try {
        context = luau._loomis_luau_context_create(
          luauHostPointer,
          nameInLuau,
          nameLength,
          sourceInLuau,
          sourceLength,
          errorInLuau,
          512,
        );
      } catch (error) {
        console.warn("[loomis luau] create threw", error, error && error.stack);
      }
      luau._free(nameInLuau);
      luau._free(sourceInLuau);
      if (!context) {
        let end = errorInLuau;
        while (luau.HEAPU8[end] !== 0) end += 1;
        console.warn("[loomis luau] " + decoder.decode(luau.HEAPU8.slice(errorInLuau, end)));
      }
      luau._free(errorInLuau);
      return context || 0;
    },

    loomis_luau_context_update(context, entity, dt) {
      return luau ? luau._loomis_luau_context_update(context, entity, dt) : 0;
    },

    loomis_luau_context_start(context, entity) {
      return luau ? luau._loomis_luau_context_start(context, entity) : 0;
    },

    loomis_luau_context_destroy_entity(context, entity) {
      return luau ? luau._loomis_luau_context_destroy_entity(context, entity) : 0;
    },

    loomis_luau_context_frame(context, dt) {
      return luau ? luau._loomis_luau_context_frame(context, dt) : 0;
    },

    loomis_luau_context_advance(context, dt) {
      return luau ? luau._loomis_luau_context_advance(context, dt) : 0;
    },

    loomis_luau_context_dispatch_event(context, namePointer, nameLength, kind, number, boolean, textPointer, textLength) {
      if (!luau) return 0;
      const nameBytes = nameLength > 0 ? new Uint8Array(memory.buffer, namePointer, nameLength) : new Uint8Array(0);
      const textBytes = textLength > 0 ? new Uint8Array(memory.buffer, textPointer, textLength) : new Uint8Array(0);
      const nameInLuau = luau._malloc(nameLength + 1);
      const textInLuau = luau._malloc(textLength + 1);
      if (!nameInLuau || !textInLuau) {
        if (nameInLuau) luau._free(nameInLuau);
        if (textInLuau) luau._free(textInLuau);
        return 0;
      }
      if (nameLength > 0) luau.HEAPU8.set(nameBytes, nameInLuau);
      luau.HEAPU8[nameInLuau + nameLength] = 0;
      if (textLength > 0) luau.HEAPU8.set(textBytes, textInLuau);
      luau.HEAPU8[textInLuau + textLength] = 0;
      const result = luau._loomis_luau_context_dispatch_event(
        context,
        nameInLuau,
        nameLength,
        kind,
        number,
        boolean,
        textInLuau,
        textLength,
      );
      luau._free(nameInLuau);
      luau._free(textInLuau);
      return result;
    },

    loomis_luau_context_set_budget(context, checkBudget, timeBudget) {
      if (luau && context) luau._loomis_luau_context_set_budget(context, checkBudget, timeBudget);
    },

    loomis_luau_context_set_memory_budget(context, budgetBytes) {
      if (luau && context) luau._loomis_luau_context_set_memory_budget(context, budgetBytes);
    },

    loomis_luau_context_reload(context, namePointer, nameLength, sourcePointer, sourceLength, entity, errorPointer, errorCapacity) {
      if (!luau || !context) return -1;
      const name = nameLength > 0 ? new Uint8Array(memory.buffer, namePointer, nameLength) : new Uint8Array(0);
      const source = new Uint8Array(memory.buffer, sourcePointer, sourceLength);
      const capacity = Math.max(errorCapacity, 512);
      const nameInLuau = luau._malloc(nameLength + 1);
      const sourceInLuau = luau._malloc(Math.max(sourceLength, 1));
      const errorInLuau = luau._malloc(capacity);
      if (!nameInLuau || !sourceInLuau || !errorInLuau) {
        if (nameInLuau) luau._free(nameInLuau);
        if (sourceInLuau) luau._free(sourceInLuau);
        if (errorInLuau) luau._free(errorInLuau);
        return -1;
      }
      if (nameLength > 0) luau.HEAPU8.set(name, nameInLuau);
      luau.HEAPU8[nameInLuau + nameLength] = 0;
      luau.HEAPU8.set(source, sourceInLuau);
      luau.HEAPU8[errorInLuau] = 0;
      let status = -1;
      try {
        status = luau._loomis_luau_context_reload(
          context,
          nameInLuau,
          nameLength,
          sourceInLuau,
          sourceLength,
          entity,
          errorInLuau,
          capacity,
        );
      } catch (error) {
        console.warn("[loomis luau] reload threw", error, error && error.stack);
      }
      if (status < 0 && errorPointer && errorCapacity > 0) {
        const bytes = new Uint8Array(capacity);
        let end = 0;
        while (end < capacity && luau.HEAPU8[errorInLuau + end] !== 0) end += 1;
        bytes.set(luau.HEAPU8.subarray(errorInLuau, errorInLuau + end));
        const max = Math.min(end, errorCapacity - 1);
        new Uint8Array(memory.buffer, errorPointer, max).set(bytes.subarray(0, max));
        new Uint8Array(memory.buffer, errorPointer + max, 1)[0] = 0;
      }
      luau._free(nameInLuau);
      luau._free(sourceInLuau);
      luau._free(errorInLuau);
      return status;
    },

    loomis_luau_context_validate_source(namePointer, nameLength, sourcePointer, sourceLength, errorPointer, errorCapacity) {
      if (!luau) return 0;
      const name = nameLength > 0 ? new Uint8Array(memory.buffer, namePointer, nameLength) : new Uint8Array(0);
      const source = new Uint8Array(memory.buffer, sourcePointer, sourceLength);
      const capacity = Math.max(errorCapacity, 256);
      const nameInLuau = luau._malloc(nameLength + 1);
      const sourceInLuau = luau._malloc(Math.max(sourceLength, 1));
      const errorInLuau = luau._malloc(capacity);
      if (!nameInLuau || !sourceInLuau || !errorInLuau) {
        if (nameInLuau) luau._free(nameInLuau);
        if (sourceInLuau) luau._free(sourceInLuau);
        if (errorInLuau) luau._free(errorInLuau);
        return 0;
      }
      if (nameLength > 0) luau.HEAPU8.set(name, nameInLuau);
      luau.HEAPU8[nameInLuau + nameLength] = 0;
      luau.HEAPU8.set(source, sourceInLuau);
      luau.HEAPU8[errorInLuau] = 0;
      const ok = luau._loomis_luau_context_validate_source(
        nameInLuau,
        nameLength,
        sourceInLuau,
        sourceLength,
        errorInLuau,
        capacity,
      );
      if (!ok) {
        let end = errorInLuau;
        while (end < errorInLuau + capacity && luau.HEAPU8[end] !== 0) end += 1;
        const message = decoder.decode(luau.HEAPU8.slice(errorInLuau, end));
        console.warn("[loomis luau] Luau reload failed: " + message);
        if (errorPointer && errorCapacity > 0) {
          const encoded = encoder.encode(message);
          const count = Math.min(encoded.length, errorCapacity - 1);
          new Uint8Array(memory.buffer, errorPointer, count).set(encoded.subarray(0, count));
          new Uint8Array(memory.buffer, errorPointer + count, 1)[0] = 0;
        }
      }
      luau._free(nameInLuau);
      luau._free(sourceInLuau);
      luau._free(errorInLuau);
      return ok;
    },

    loomis_luau_context_get_behavior_declaration(context, outPointer) {
      return engineBehaviorDeclaration(context, outPointer);
    },

    loomis_luau_context_invoke_behavior(context, entity, hook, dt, valuesPointer, valueCount, errorPointer, errorCapacity) {
      return invokeLuauBehavior(context, entity, hook, dt, valuesPointer, valueCount, errorPointer, errorCapacity);
    },

    loomis_luau_context_destroy(context) {
      releaseLuauBehaviorScratch(context);
      if (luau && context) luau._loomis_luau_context_destroy(context);
    },

    // Browser project persistence hooks (native hosts use disk directly).
    loomis_host_pick_folder() {
      if (!("showDirectoryPicker" in window)) return 0;
      void pickProjectFolder();
      return 1;
    },

    loomis_host_persistence_mode() {
      return projectDirectoryHandle ? 1 : 2;
    },

    loomis_host_pick_files() {
      if (!ready) return 0;
      return pickProjectFiles();
    },

    loomis_host_download_project() {
      if (!ready) return 0;
      return downloadProjectArchive();
    },

    loomis_host_write_file(pathPointer, pathLength, dataPointer, dataLength) {
      if (!wasm) return 0;
      const relative = decoder.decode(bytes(pathPointer, pathLength));
      const copy = new Uint8Array(memory.buffer, dataPointer, dataLength).slice();
      projectFileMap.set(relative, copy);
      if (projectDirectoryHandle) {
        const handle = projectDirectoryHandle;
        void writeDirectoryFile(handle, relative, copy).then(() => {
          projectSnapshots.set(relative, copy);
          notifyWriteResult(relative, true);
        }).catch((error) => {
          console.error("[loomis] folder write failed", relative, error);
          notifyWriteResult(relative, false);
        });
        return 1;
      }
      projectSnapshots.set(relative, copy);
      void persistFallbackWrite(relative, copy).then((ok) => {
        notifyWriteResult(relative, ok);
      }).catch((error) => {
        console.error("[loomis] browser storage write failed", relative, error);
        notifyWriteResult(relative, false);
      });
      return 2;
    },

  };

  function readLuauCString(pointer) {
    let end = pointer;
    while (luau.HEAPU8[end] !== 0) end += 1;
    return decoder.decode(luau.HEAPU8.slice(pointer, end));
  }

  function installLuauHostCallbacks() {
    const logFunction = luau.addFunction((_userdata, messagePointer) => {
      console.warn("[loomis luau] " + readLuauCString(messagePointer));
    }, "vii");
    const inputFunction = luau.addFunction((_userdata, axis) => {
      return wasm ? wasm.loomis_script_input_axis(axis) : 0;
    }, "dii");
    const moveFunction = luau.addFunction((_userdata, dx, dy) => {
      if (wasm) wasm.loomis_script_move_player(dx, dy);
    }, "vidd");
    const orbitFunction = luau.addFunction((_userdata, yaw, pitch, zoom) => {
      if (wasm) wasm.loomis_script_orbit_camera(yaw, pitch, zoom);
    }, "viddd");
    const findFunction = luau.addFunction((_userdata, namePointer) => {
      if (!wasm) return 0;
      const name = readLuauCString(namePointer);
      const bytes = encoder.encode(name);
      const pointer = wasm.loomis_alloc(bytes.length);
      if (!pointer) return 0;
      new Uint8Array(memory.buffer, pointer, bytes.length).set(bytes);
      const result = wasm.loomis_script_find_entity(pointer, bytes.length);
      wasm.loomis_free(pointer, bytes.length);
      return result;
    }, "dii");
    const get2dFunction = luau.addFunction((_userdata, entity, outX, outY) => {
      if (!wasm) return 0;
      const x = wasm.loomis_script_get2d_x(entity);
      if (Number.isNaN(x)) return 0;
      const y = wasm.loomis_script_get2d_y(entity);
      luau.HEAPF64[outX >> 3] = x;
      luau.HEAPF64[outY >> 3] = y;
      return 1;
    }, "iidii");
    const set2dFunction = luau.addFunction((_userdata, entity, x, y) => {
      return wasm ? wasm.loomis_script_set2d(entity, x, y) : 0;
    }, "iiddd");
    const get3dFunction = luau.addFunction((_userdata, entity, outX, outY, outZ) => {
      if (!wasm) return 0;
      const x = wasm.loomis_script_get3d_x(entity);
      if (Number.isNaN(x)) return 0;
      luau.HEAPF64[outX >> 3] = x;
      luau.HEAPF64[outY >> 3] = wasm.loomis_script_get3d_y(entity);
      luau.HEAPF64[outZ >> 3] = wasm.loomis_script_get3d_z(entity);
      return 1;
    }, "iidiii");
    const set3dFunction = luau.addFunction((_userdata, entity, x, y, z) => {
      return wasm ? wasm.loomis_script_set3d(entity, x, y, z) : 0;
    }, "iidddd");
    const playSoundFunction = luau.addFunction((_userdata, sound, volume, loop) => {
      if (wasm) wasm.loomis_script_play_sound(sound, volume, loop);
    }, "viidi");

    const getFieldFunction = luau.addFunction((_userdata, entity, componentPointer, fieldPointer, outNumber, outBoolean) => {
      if (!wasm) return 0;
      const component = encoder.encode(readLuauCString(componentPointer));
      const field = encoder.encode(readLuauCString(fieldPointer));
      const componentInEngine = wasm.loomis_alloc(component.length);
      const fieldInEngine = wasm.loomis_alloc(field.length);
      const outputInEngine = wasm.loomis_alloc(16);
      if (!componentInEngine || !fieldInEngine || !outputInEngine) return 0;
      new Uint8Array(memory.buffer, componentInEngine, component.length).set(component);
      new Uint8Array(memory.buffer, fieldInEngine, field.length).set(field);
      const kind = wasm.loomis_script_get_field(entity, componentInEngine, component.length, fieldInEngine, field.length, outputInEngine);
      if (kind !== 0) {
        const output = new Float64Array(memory.buffer, outputInEngine, 2);
        if (kind === 1) luau.HEAPF64[outNumber >> 3] = output[0];
        if (kind === 2) luau.HEAP32[outBoolean >> 2] = output[0] !== 0 ? 1 : 0;
      }
      wasm.loomis_free(componentInEngine, component.length);
      wasm.loomis_free(fieldInEngine, field.length);
      wasm.loomis_free(outputInEngine, 16);
      return kind;
    }, "iidiiii");
    const setFieldFunction = luau.addFunction((_userdata, entity, componentPointer, fieldPointer, isBoolean, number, boolean) => {
      if (!wasm) return 0;
      const component = encoder.encode(readLuauCString(componentPointer));
      const field = encoder.encode(readLuauCString(fieldPointer));
      const componentInEngine = wasm.loomis_alloc(component.length);
      const fieldInEngine = wasm.loomis_alloc(field.length);
      if (!componentInEngine || !fieldInEngine) return 0;
      new Uint8Array(memory.buffer, componentInEngine, component.length).set(component);
      new Uint8Array(memory.buffer, fieldInEngine, field.length).set(field);
      const ok = wasm.loomis_script_set_field(entity, componentInEngine, component.length, fieldInEngine, field.length, isBoolean, number, boolean);
      wasm.loomis_free(componentInEngine, component.length);
      wasm.loomis_free(fieldInEngine, field.length);
      return ok;
    }, "iidiiidi");

    function callQueryCount(componentPointers) {
      if (!wasm) return 0;
      const encoded = componentPointers.map((pointer) => (pointer ? encoder.encode(readLuauCString(pointer)) : null));
      const allocated = encoded.map((bytes) => {
        if (!bytes) return 0;
        const pointer = wasm.loomis_alloc(bytes.length);
        if (pointer) new Uint8Array(memory.buffer, pointer, bytes.length).set(bytes);
        return pointer;
      });
      const count = wasm.loomis_script_query_count(
        allocated[0], encoded[0] ? encoded[0].length : 0,
        allocated[1], encoded[1] ? encoded[1].length : 0,
        allocated[2], encoded[2] ? encoded[2].length : 0,
      );
      for (let i = 0; i < 3; i += 1) {
        if (allocated[i] && encoded[i]) wasm.loomis_free(allocated[i], encoded[i].length);
      }
      return count;
    }

    function callQueryEntity(componentPointers, index) {
      if (!wasm) return 0;
      const encoded = componentPointers.map((pointer) => (pointer ? encoder.encode(readLuauCString(pointer)) : null));
      const allocated = encoded.map((bytes) => {
        if (!bytes) return 0;
        const pointer = wasm.loomis_alloc(bytes.length);
        if (pointer) new Uint8Array(memory.buffer, pointer, bytes.length).set(bytes);
        return pointer;
      });
      const entity = wasm.loomis_script_query_entity(
        allocated[0], encoded[0] ? encoded[0].length : 0,
        allocated[1], encoded[1] ? encoded[1].length : 0,
        allocated[2], encoded[2] ? encoded[2].length : 0,
        index,
      );
      for (let i = 0; i < 3; i += 1) {
        if (allocated[i] && encoded[i]) wasm.loomis_free(allocated[i], encoded[i].length);
      }
      return entity;
    }

    const queryCountFunction = luau.addFunction((_userdata, c1, c2, c3) => {
      return callQueryCount([c1, c2, c3]);
    }, "iiiii");
    const queryEntityFunction = luau.addFunction((_userdata, c1, c2, c3, index) => {
      return callQueryEntity([c1, c2, c3], index);
    }, "diiiii");
    const despawnFunction = luau.addFunction((_userdata, entity) => {
      return wasm ? wasm.loomis_script_despawn(entity) : 0;
    }, "iid");
    const isAliveFunction = luau.addFunction((_userdata, entity) => {
      return wasm ? wasm.loomis_script_is_alive(entity) : 0;
    }, "iid");

    const spawnFunction = luau.addFunction((_userdata) => {
      return wasm ? wasm.loomis_script_spawn() : 0;
    }, "di");
    const insertFunction = luau.addFunction((_userdata, entity, componentPointer) => {
      if (!wasm) return 0;
      const component = encoder.encode(readLuauCString(componentPointer));
      const pointer = wasm.loomis_alloc(component.length);
      if (!pointer) return 0;
      new Uint8Array(memory.buffer, pointer, component.length).set(component);
      const result = wasm.loomis_script_insert(entity, pointer, component.length);
      wasm.loomis_free(pointer, component.length);
      return result;
    }, "iidi");
    const removeFunction = luau.addFunction((_userdata, entity, componentPointer) => {
      if (!wasm) return 0;
      const component = encoder.encode(readLuauCString(componentPointer));
      const pointer = wasm.loomis_alloc(component.length);
      if (!pointer) return 0;
      new Uint8Array(memory.buffer, pointer, component.length).set(component);
      const result = wasm.loomis_script_remove(entity, pointer, component.length);
      wasm.loomis_free(pointer, component.length);
      return result;
    }, "iidi");

    const getVectorFunction = luau.addFunction((_userdata, entity, componentPointer, fieldPointer, outValues, maxValues) => {
      if (!wasm) return 0;
      const component = encoder.encode(readLuauCString(componentPointer));
      const field = encoder.encode(readLuauCString(fieldPointer));
      const componentInEngine = wasm.loomis_alloc(component.length);
      const fieldInEngine = wasm.loomis_alloc(field.length);
      const valuesInEngine = wasm.loomis_alloc(maxValues * 8);
      if (!componentInEngine || !fieldInEngine || !valuesInEngine) return 0;
      new Uint8Array(memory.buffer, componentInEngine, component.length).set(component);
      new Uint8Array(memory.buffer, fieldInEngine, field.length).set(field);
      const count = wasm.loomis_script_get_vector(entity, componentInEngine, component.length, fieldInEngine, field.length, valuesInEngine, maxValues);
      if (count > 0) {
        const values = new Float64Array(memory.buffer, valuesInEngine, count);
        for (let i = 0; i < count; i += 1) luau.HEAPF64[(outValues >> 3) + i] = values[i];
      }
      wasm.loomis_free(componentInEngine, component.length);
      wasm.loomis_free(fieldInEngine, field.length);
      wasm.loomis_free(valuesInEngine, maxValues * 8);
      return count;
    }, "iidiiii");
    const setVectorFunction = luau.addFunction((_userdata, entity, componentPointer, fieldPointer, valuesPointer, count) => {
      if (!wasm) return 0;
      const component = encoder.encode(readLuauCString(componentPointer));
      const field = encoder.encode(readLuauCString(fieldPointer));
      const componentInEngine = wasm.loomis_alloc(component.length);
      const fieldInEngine = wasm.loomis_alloc(field.length);
      const valuesInEngine = wasm.loomis_alloc(count * 8);
      if (!componentInEngine || !fieldInEngine || !valuesInEngine) return 0;
      new Uint8Array(memory.buffer, componentInEngine, component.length).set(component);
      new Uint8Array(memory.buffer, fieldInEngine, field.length).set(field);
      new Float64Array(memory.buffer, valuesInEngine, count).set(new Float64Array(luau.HEAPF64.buffer, valuesPointer, count));
      const ok = wasm.loomis_script_set_vector(entity, componentInEngine, component.length, fieldInEngine, field.length, valuesInEngine, count);
      wasm.loomis_free(componentInEngine, component.length);
      wasm.loomis_free(fieldInEngine, field.length);
      wasm.loomis_free(valuesInEngine, count * 8);
      return ok;
    }, "iidiiii");

    const getScale3dFunction = luau.addFunction((_userdata, entity, outX, outY, outZ) => {
      if (!wasm) return 0;
      const x = wasm.loomis_script_get_scale3d_x(entity);
      if (Number.isNaN(x)) return 0;
      luau.HEAPF64[outX >> 3] = x;
      luau.HEAPF64[outY >> 3] = wasm.loomis_script_get_scale3d_y(entity);
      luau.HEAPF64[outZ >> 3] = wasm.loomis_script_get_scale3d_z(entity);
      return 1;
    }, "iidiii");
    const setScale3dFunction = luau.addFunction((_userdata, entity, x, y, z) => {
      return wasm ? wasm.loomis_script_set_scale3d(entity, x, y, z) : 0;
    }, "iidddd");
    const emitEventFunction = luau.addFunction((_userdata, namePointer, kind, number, boolean, textPointer) => {
      if (!wasm) return 0;
      const name = encoder.encode(readLuauCString(namePointer));
      const text = kind === 3 ? encoder.encode(readLuauCString(textPointer)) : new Uint8Array(0);
      const nameBuffer = Math.max(name.length, 1);
      const textBuffer = Math.max(text.length, 1);
      const nameInEngine = wasm.loomis_alloc(nameBuffer);
      const textInEngine = wasm.loomis_alloc(textBuffer);
      if (!nameInEngine || !textInEngine) {
        if (nameInEngine) wasm.loomis_free(nameInEngine, nameBuffer);
        if (textInEngine) wasm.loomis_free(textInEngine, textBuffer);
        return 0;
      }
      if (name.length > 0) new Uint8Array(memory.buffer, nameInEngine, name.length).set(name);
      if (text.length > 0) new Uint8Array(memory.buffer, textInEngine, text.length).set(text);
      const result = wasm.loomis_script_emit_event(
        nameInEngine,
        name.length,
        kind,
        number,
        boolean,
        textInEngine,
        text.length,
      );
      wasm.loomis_free(nameInEngine, nameBuffer);
      wasm.loomis_free(textInEngine, textBuffer);
      return result;
    }, "iiiidii");
    const meshHandleFunction = luau.addFunction((_userdata, namePointer) => {
      if (!wasm || !wasm.loomis_script_mesh_handle) return 0;
      const name = encoder.encode(readLuauCString(namePointer));
      const size = Math.max(name.length, 1);
      const pointer = wasm.loomis_alloc(size);
      if (!pointer) return 0;
      if (name.length > 0) new Uint8Array(memory.buffer, pointer, name.length).set(name);
      const result = wasm.loomis_script_mesh_handle(pointer, name.length);
      wasm.loomis_free(pointer, size);
      return result;
    }, "dii");
    const setHudFunction = luau.addFunction((_userdata, slot, textPointer) => {
      if (!wasm || !wasm.loomis_script_set_hud) return;
      const text = encoder.encode(readLuauCString(textPointer));
      const size = Math.max(text.length, 1);
      const pointer = wasm.loomis_alloc(size);
      if (!pointer) return;
      if (text.length > 0) new Uint8Array(memory.buffer, pointer, text.length).set(text);
      wasm.loomis_script_set_hud(slot, pointer, text.length);
      wasm.loomis_free(pointer, size);
    }, "viii");
    const setHudPanelFunction = luau.addFunction((_userdata, labelPointer, value, max) => {
      if (!wasm || !wasm.loomis_script_set_hud_panel) return;
      const label = encoder.encode(readLuauCString(labelPointer));
      const size = Math.max(label.length, 1);
      const pointer = wasm.loomis_alloc(size);
      if (!pointer) return;
      if (label.length > 0) new Uint8Array(memory.buffer, pointer, label.length).set(label);
      wasm.loomis_script_set_hud_panel(pointer, label.length, value, max);
      wasm.loomis_free(pointer, size);
    }, "viidd");

    const loadModuleFunction = luau.addFunction((_userdata, namePointer, bufferPointer, capacity) => {
      if (!wasm || !wasm.loomis_script_source) return -1;
      const name = encoder.encode(readLuauCString(namePointer));
      const nameSize = Math.max(name.length, 1);
      const nameInEngine = wasm.loomis_alloc(nameSize);
      if (!nameInEngine) return -1;
      if (name.length > 0) new Uint8Array(memory.buffer, nameInEngine, name.length).set(name);
      const length = wasm.loomis_script_source(nameInEngine, name.length, 0, 0);
      if (length < 0) {
        wasm.loomis_free(nameInEngine, nameSize);
        return -1;
      }
      if (capacity <= 0 || !bufferPointer) {
        wasm.loomis_free(nameInEngine, nameSize);
        return length;
      }
      if (capacity < length) {
        wasm.loomis_free(nameInEngine, nameSize);
        return -1;
      }
      const sourceSize = Math.max(length, 1);
      const sourceInEngine = wasm.loomis_alloc(sourceSize);
      if (!sourceInEngine) {
        wasm.loomis_free(nameInEngine, nameSize);
        return -1;
      }
      const copied = wasm.loomis_script_source(nameInEngine, name.length, sourceInEngine, capacity);
      if (copied === length) {
        luau.HEAPU8.set(new Uint8Array(memory.buffer, sourceInEngine, length), bufferPointer);
      }
      wasm.loomis_free(sourceInEngine, sourceSize);
      wasm.loomis_free(nameInEngine, nameSize);
      return copied;
    }, "iiiii");

    // LoomisScriptHost layout: userdata, log, input_axis, move_player, orbit_camera,
    // find_entity, get/set_position2d, get/set_position3d, play_sound, get_field, set_field,
    // query_count, query_entity, despawn, is_alive, spawn, insert, remove, get_vector,
    // set_vector, get_scale3d, set_scale3d, emit_event, mesh_handle, set_hud, set_hud_panel,
    // load_module (29 fields).
    luauHostPointer = luau._malloc(116);
    const words = luauHostPointer >> 2;
    luau.HEAP32[words] = 0;
    luau.HEAP32[words + 1] = logFunction;
    luau.HEAP32[words + 2] = inputFunction;
    luau.HEAP32[words + 3] = moveFunction;
    luau.HEAP32[words + 4] = orbitFunction;
    luau.HEAP32[words + 5] = findFunction;
    luau.HEAP32[words + 6] = get2dFunction;
    luau.HEAP32[words + 7] = set2dFunction;
    luau.HEAP32[words + 8] = get3dFunction;
    luau.HEAP32[words + 9] = set3dFunction;
    luau.HEAP32[words + 10] = playSoundFunction;
    luau.HEAP32[words + 11] = getFieldFunction;
    luau.HEAP32[words + 12] = setFieldFunction;
    luau.HEAP32[words + 13] = queryCountFunction;
    luau.HEAP32[words + 14] = queryEntityFunction;
    luau.HEAP32[words + 15] = despawnFunction;
    luau.HEAP32[words + 16] = isAliveFunction;
    luau.HEAP32[words + 17] = spawnFunction;
    luau.HEAP32[words + 18] = insertFunction;
    luau.HEAP32[words + 19] = removeFunction;
    luau.HEAP32[words + 20] = getVectorFunction;
    luau.HEAP32[words + 21] = setVectorFunction;
    luau.HEAP32[words + 22] = getScale3dFunction;
    luau.HEAP32[words + 23] = setScale3dFunction;
    luau.HEAP32[words + 24] = emitEventFunction;
    luau.HEAP32[words + 25] = meshHandleFunction;
    luau.HEAP32[words + 26] = setHudFunction;
    luau.HEAP32[words + 27] = setHudPanelFunction;
    luau.HEAP32[words + 28] = loadModuleFunction;
  }

  function cssSize() {
    return {
      width: Math.max(1, Math.round(canvas.clientWidth || 1280)),
      height: Math.max(1, Math.round(canvas.clientHeight || 800)),
    };
  }

  function hasCoarsePointer() {
    return Boolean(window.matchMedia && window.matchMedia("(pointer: coarse)").matches);
  }

  function currentDpr() {
    const value = Number(window.devicePixelRatio) || 1;
    return Math.min(Math.max(value, 0.5), hasCoarsePointer() ? 2 : 4);
  }

  function backingSize() {
    const css = cssSize();
    const dpr = currentDpr();
    return {
      width: Math.max(1, Math.round(css.width * dpr)),
      height: Math.max(1, Math.round(css.height * dpr)),
      dpr,
    };
  }

  function requestFrame() {
    if (!ready || scheduled) return;
    scheduled = true;
    requestAnimationFrame(frame);
  }

  function frame(now) {
    scheduled = false;
    if (!ready) return;
    flushUiTouchScroll();
    const timingNow = typeof performance !== "undefined" && performance.now ? () => performance.now() : () => Date.now();
    const started = timingNow();
    if (!lastFrameTime) lastFrameTime = now;
    const deltaSeconds = Math.min(Math.max((now - lastFrameTime) / 1000, 0), 0.05);
    lastFrameTime = now;
    const playing = wasm.loomis_editor_frame(deltaSeconds) !== 0;
    syncImeInput();
    frames += 1;
    const elapsed = timingNow() - started;
    frameTimeSamples.push(elapsed);
    if (frameTimeSamples.length > 4096) frameTimeSamples.shift();
    frameTimeTotalMs += elapsed;
    frameTimeCount += 1;
    if (playing || wasm.loomis_editor_needs_redraw() !== 0) requestFrame();
  }

  function frameStats() {
    if (frameTimeSamples.length === 0) {
      return { avgMs: 0, p95Ms: 0, maxMs: 0, samples: 0 };
    }
    const sorted = frameTimeSamples.slice().sort((a, b) => a - b);
    const average = sorted.reduce((total, value) => total + value, 0) / sorted.length;
    const p95Index = Math.min(sorted.length - 1, Math.floor(sorted.length * 0.95));
    return {
      avgMs: average,
      p95Ms: sorted[p95Index],
      maxMs: sorted[sorted.length - 1],
      samples: sorted.length,
    };
  }

  function resize() {
    if (!ready) return;
    const { width, height, dpr } = backingSize();
    if (canvas.width !== width) canvas.width = width;
    if (canvas.height !== height) canvas.height = height;
    wasm.loomis_editor_set_dp_ratio(dpr);
    wasm.loomis_editor_resize(width, height);
    const coarse = window.matchMedia && window.matchMedia("(pointer: coarse)").matches;
    wasm.loomis_editor_set_coarse_pointer(coarse ? 1 : 0);
    requestFrame();
  }

  function watchDpr() {
    if (!window.matchMedia) return;
    if (dprMediaQuery) dprMediaQuery.removeEventListener("change", onDprChange);
    dprMediaQuery = window.matchMedia(`(resolution: ${window.devicePixelRatio || 1}dppx)`);
    dprMediaQuery.addEventListener("change", onDprChange, { once: true });
  }

  function onDprChange() {
    resize();
    watchDpr();
  }

  function canvasPoint(event) {
    const rect = canvas.getBoundingClientRect();
    return {
      x: ((event.clientX - rect.left) / Math.max(rect.width, 1)) * canvas.width,
      y: ((event.clientY - rect.top) / Math.max(rect.height, 1)) * canvas.height,
    };
  }

  function withEngineBytes(text, call) {
    if (!wasm) return;
    const encoded = encoder.encode(text);
    const size = Math.max(encoded.length, 1);
    const pointer = wasm.loomis_alloc(size);
    if (!pointer) return;
    try {
      if (encoded.length > 0) new Uint8Array(memory.buffer, pointer, encoded.length).set(encoded);
      call(pointer, encoded.length);
    } finally {
      wasm.loomis_free(pointer, size);
    }
  }

  function sendEngineText(text) {
    if (!ready || !wasm || !text) return;
    withEngineBytes(text, (pointer, length) => wasm.loomis_editor_text_input(pointer, length));
    requestFrame();
  }

  function sendEngineKey(key) {
    if (!ready || !wasm) return;
    wasm.loomis_editor_key_down(key, 0);
    wasm.loomis_editor_key_up(key, 0);
    requestFrame();
  }

  function sendEngineIme(text, kind) {
    if (!ready || !wasm) return;
    withEngineBytes(text, (pointer, length) => {
      if (kind === "update") wasm.loomis_editor_ime_update(pointer, length);
      else wasm.loomis_editor_ime_commit(pointer, length);
    });
    requestFrame();
  }

  function ensureImeInput() {
    if (imeInput) return imeInput;
    const input = document.createElement("textarea");
    input.setAttribute("aria-hidden", "true");
    input.setAttribute("autocomplete", "off");
    input.setAttribute("autocapitalize", "off");
    input.setAttribute("autocorrect", "off");
    input.setAttribute("spellcheck", "false");
    input.setAttribute("enterkeyhint", "done");
    input.setAttribute("tabindex", "-1");
    input.rows = 1;
    input.cols = 1;
    input.style.cssText = [
      "position:fixed",
      "left:0",
      "top:0",
      "width:1px",
      "height:1px",
      "padding:0",
      "margin:0",
      "border:0",
      "outline:none",
      "resize:none",
      "overflow:hidden",
      "opacity:0",
      "color:transparent",
      "background:transparent",
      "caret-color:transparent",
      "pointer-events:none",
      "font-size:16px",
      "line-height:1.2",
      "white-space:pre",
      "z-index:-1",
    ].join(";");
    input.addEventListener("compositionstart", () => {
      imeComposing = true;
      if (ready) {
        wasm.loomis_editor_ime_begin();
        requestFrame();
      }
    });
    input.addEventListener("compositionupdate", (event) => {
      if (ready) sendEngineIme(event.data || "", "update");
    });
    input.addEventListener("compositionend", (event) => {
      const data = event.data || "";
      imeComposing = false;
      imeJustEnded = true;
      input.value = "";
      window.setTimeout(() => {
        imeJustEnded = false;
      }, 0);
      if (ready) sendEngineIme(data, "commit");
      syncImeInput();
    });
    input.addEventListener("beforeinput", (event) => {
      const type = event.inputType || "";
      if (event.isComposing || imeComposing || type.startsWith("insertComposition")) return;
      if (type === "insertText" && event.data) {
        event.preventDefault();
        sendEngineText(event.data);
      } else if (type === "insertLineBreak" || type === "insertParagraph") {
        event.preventDefault();
        sendEngineKey(KEY_ENTER);
      } else if (type.startsWith("delete")) {
        event.preventDefault();
        sendEngineKey(type.includes("Forward") ? KEY_DELETE : KEY_BACKSPACE);
      } else if (type === "insertFromPaste") {
        event.preventDefault();
        const text = event.data || (event.dataTransfer && event.dataTransfer.getData("text/plain")) || clipboardCache;
        if (text) sendEngineText(text);
      }
    });
    input.addEventListener("input", (event) => {
      if (event.isComposing || imeComposing || imeJustEnded) {
        if (imeJustEnded) input.value = "";
        return;
      }
      const value = input.value;
      if (!value) return;
      input.value = "";
      sendEngineText(value);
    });
    document.body.appendChild(input);
    imeInput = input;
    return input;
  }

  function syncImeInput() {
    if (!ready || !rml) return;
    const active = rml._loomis_ui_text_input_active() !== 0;
    if (!active) {
      imeComposing = false;
      if (imeInput && document.activeElement === imeInput) {
        imeInput.blur();
        canvas.focus();
      }
      return;
    }
    const input = ensureImeInput();
    const buffer = rml._malloc(16);
    if (buffer) {
      try {
        if (rml._loomis_ui_text_input_rect(buffer, buffer + 4, buffer + 8, buffer + 12)) {
          const values = new Int32Array(rml.HEAP32.buffer, buffer, 4);
          const rect = canvas.getBoundingClientRect();
          const scaleX = rect.width / Math.max(canvas.width, 1);
          const scaleY = rect.height / Math.max(canvas.height, 1);
          input.style.left = `${rect.left + values[0] * scaleX}px`;
          input.style.top = `${rect.top + values[1] * scaleY}px`;
          input.style.width = `${Math.max(values[2] * scaleX, 24)}px`;
          input.style.height = `${Math.max(values[3] * scaleY, 24)}px`;
        }
      } finally {
        rml._free(buffer);
      }
    }
    if (document.activeElement !== input) {
      try {
        input.focus({ preventScroll: true });
      } catch {
        input.focus();
      }
    }
  }

  async function pasteFromClipboard(modifiers) {
    if (pasteInFlight) return;
    pasteInFlight = true;
    let text = clipboardCache;
    try {
      await clipboardWriteChain;
      if (navigator.clipboard && navigator.clipboard.readText) {
        text = await navigator.clipboard.readText();
      }
    } catch {
      // Permission denied or insecure context: fall back to the in-host cache.
    }
    pasteInFlight = false;
    clipboardCache = text || "";
    if (!ready || !wasm) return;
    const key = KEY_LETTER_BASE + 21; // V
    const pasteModifiers = modifiers | 1;
    wasm.loomis_editor_key_down(key, pasteModifiers);
    wasm.loomis_editor_key_up(key, pasteModifiers);
    requestFrame();
    syncImeInput();
  }

  function mapButton(button) {
    if (button === 0) return 0;
    if (button === 1) return 2;
    if (button === 2) return 1;
    return -1;
  }

  function mapModifiers(event) {
    return (
      (event.ctrlKey || event.metaKey ? 1 : 0) |
      (event.shiftKey ? 2 : 0) |
      (event.altKey ? 4 : 0) |
      (event.metaKey ? 8 : 0)
    );
  }

  function mapKey(event) {
    const key = event.key;
    if (key === "Backspace") return KEY_BACKSPACE;
    if (key === "Tab") return KEY_TAB;
    if (key === "Enter") return KEY_ENTER;
    if (key === "Escape") return KEY_ESCAPE;
    if (key === "ArrowLeft") return KEY_LEFT;
    if (key === "ArrowRight") return KEY_RIGHT;
    if (key === "ArrowUp") return KEY_UP;
    if (key === "ArrowDown") return KEY_DOWN;
    if (key === "Home") return KEY_HOME;
    if (key === "End") return KEY_END;
    if (key === "Delete") return KEY_DELETE;
    if (key.length === 1) {
      const upper = key.toUpperCase();
      if (upper >= "A" && upper <= "Z") {
        return KEY_LETTER_BASE + (upper.charCodeAt(0) - 65);
      }
    }
    return 0;
  }

  const activePointerButtons = new Map();
  const activeTouchPoints = new Map();
  const ignoredTouchPointers = new Set();
  let touchGestureActive = false;
  let touchPanPointerId = null;
  let touchPanStart = null;
  let touchPanMoved = false;
  let touchOrbitPointerId = null;
  let touchOrbitStart = null;
  let touchOrbitMoved = false;
  let touchScrollPointerId = null;
  let touchScrollStart = null;
  let touchScrollLast = null;
  let touchScrollMoved = false;
  let pendingUiTouchScrollDelta = 0;

  function flushUiTouchScroll() {
    if (pendingUiTouchScrollDelta === 0) return;
    wasm.loomis_editor_touch_scroll_by(pendingUiTouchScrollDelta);
    pendingUiTouchScrollDelta = 0;
  }

  function touchPair() {
    return [...activeTouchPoints.entries()].filter(([pointerId]) => !ignoredTouchPointers.has(pointerId)).slice(0, 2);
  }

  function midpointAndDistance(pair) {
    const a = pair[0][1];
    const b = pair[1][1];
    const dx = b.x - a.x;
    const dy = b.y - a.y;
    return {
      x: (a.x + b.x) * 0.5,
      y: (a.y + b.y) * 0.5,
      distance: Math.hypot(dx, dy),
    };
  }

  window.addEventListener("pointermove", (event) => {
    if (!ready) return;
    const p = canvasPoint(event);
    if (event.pointerType === "touch") {
      const previousPair = touchPair();
      activeTouchPoints.set(event.pointerId, p);
      if (ignoredTouchPointers.has(event.pointerId)) return;
      if (touchGestureActive) {
        const nextPair = touchPair();
        if (previousPair.length === 2 && nextPair.length === 2) {
          const before = midpointAndDistance(previousPair);
          const after = midpointAndDistance(nextPair);
          wasm.loomis_editor_touch_pinch(before.x, before.y, after.x, after.y, before.distance, after.distance);
          requestFrame();
        }
        return;
      }
      if (touchPanPointerId === event.pointerId) {
        if (!touchPanMoved && Math.hypot(p.x - touchPanStart.x, p.y - touchPanStart.y) < 6) return;
        touchPanMoved = true;
        wasm.loomis_editor_touch_pan(p.x, p.y);
        requestFrame();
        return;
      }
      if (touchOrbitPointerId === event.pointerId) {
        if (!touchOrbitMoved && Math.hypot(p.x - touchOrbitStart.x, p.y - touchOrbitStart.y) < 6) return;
        touchOrbitMoved = true;
        wasm.loomis_editor_touch_orbit(p.x, p.y);
        requestFrame();
        return;
      }
      if (touchScrollPointerId === event.pointerId) {
        if (!touchScrollMoved && Math.hypot(p.x - touchScrollStart.x, p.y - touchScrollStart.y) < 6) return;
        touchScrollMoved = true;
        pendingUiTouchScrollDelta += p.y - touchScrollLast.y;
        touchScrollLast = p;
        requestFrame();
        return;
      }
    }
    wasm.loomis_editor_pointer_move(p.x, p.y);
    requestFrame();
  });

  canvas.addEventListener("pointerdown", (event) => {
    if (!ready) return;
    event.preventDefault();
    try {
      canvas.setPointerCapture(event.pointerId);
    } catch (_) {
      // The pointer may already have ended while the browser was dispatching this event.
    }
    canvas.focus();
    const p = canvasPoint(event);
    if (event.pointerType === "touch") {
      activeTouchPoints.set(event.pointerId, p);
      if (touchGestureActive) {
        ignoredTouchPointers.add(event.pointerId);
        return;
      }
      if (touchPair().length >= 2) {
        const pair = touchPair();
        const center = midpointAndDistance(pair);
        if (wasm.loomis_editor_touch_begin(center.x, center.y)) {
          touchGestureActive = true;
          if (touchPanPointerId !== null) {
            wasm.loomis_editor_touch_pan_end();
            touchPanPointerId = null;
            touchPanStart = null;
            touchPanMoved = false;
          }
          if (touchOrbitPointerId !== null) {
            wasm.loomis_editor_touch_orbit_end();
            touchOrbitPointerId = null;
            touchOrbitStart = null;
            touchOrbitMoved = false;
          }
          if (touchScrollPointerId !== null) {
            flushUiTouchScroll();
            wasm.loomis_editor_touch_scroll_end();
            touchScrollPointerId = null;
            touchScrollStart = null;
            touchScrollLast = null;
            touchScrollMoved = false;
          }
          for (const [pointerId, point] of pair) {
            const activeButton = activePointerButtons.get(pointerId);
            if (activeButton !== undefined) {
              wasm.loomis_editor_pointer_up(point.x, point.y, activeButton);
              activePointerButtons.delete(pointerId);
            }
          }
          requestFrame();
        } else {
          ignoredTouchPointers.add(event.pointerId);
        }
        return;
      }
      if (wasm.loomis_editor_touch_scroll_begin(p.x, p.y)) {
        touchScrollPointerId = event.pointerId;
        touchScrollStart = p;
        touchScrollLast = p;
        touchScrollMoved = false;
        pendingUiTouchScrollDelta = 0;
        requestFrame();
        return;
      }
      if (wasm.loomis_editor_touch_pan_begin(p.x, p.y)) {
        touchPanPointerId = event.pointerId;
        touchPanStart = p;
        touchPanMoved = false;
        requestFrame();
        return;
      }
      if (wasm.loomis_editor_touch_orbit_begin(p.x, p.y)) {
        touchOrbitPointerId = event.pointerId;
        touchOrbitStart = p;
        touchOrbitMoved = false;
        requestFrame();
        return;
      }
    }
    const button = mapButton(event.button);
    if (button >= 0) {
      activePointerButtons.set(event.pointerId, button);
      wasm.loomis_editor_pointer_down(p.x, p.y, button);
    }
    syncImeInput();
    requestFrame();
  });

  window.addEventListener("pointerup", (event) => {
    if (!ready) return;
    const p = canvasPoint(event);
    if (event.pointerType === "touch") {
      activeTouchPoints.delete(event.pointerId);
      if (touchGestureActive) {
        if (activeTouchPoints.size === 0) {
          touchGestureActive = false;
          ignoredTouchPointers.clear();
        }
        requestFrame();
        return;
      }
      if (touchPanPointerId === event.pointerId) {
        wasm.loomis_editor_touch_pan_end();
        if (!touchPanMoved) {
          wasm.loomis_editor_pointer_down(p.x, p.y, 0);
          wasm.loomis_editor_pointer_up(p.x, p.y, 0);
        }
        touchPanPointerId = null;
        touchPanStart = null;
        touchPanMoved = false;
        requestFrame();
        return;
      }
      if (touchOrbitPointerId === event.pointerId) {
        wasm.loomis_editor_touch_orbit_end();
        if (!touchOrbitMoved) {
          wasm.loomis_editor_pointer_down(p.x, p.y, 0);
          wasm.loomis_editor_pointer_up(p.x, p.y, 0);
        }
        touchOrbitPointerId = null;
        touchOrbitStart = null;
        touchOrbitMoved = false;
        requestFrame();
        return;
      }
      if (touchScrollPointerId === event.pointerId) {
        flushUiTouchScroll();
        wasm.loomis_editor_touch_scroll_end();
        if (!touchScrollMoved) {
          wasm.loomis_editor_pointer_down(p.x, p.y, 0);
          wasm.loomis_editor_pointer_up(p.x, p.y, 0);
        }
        touchScrollPointerId = null;
        touchScrollStart = null;
        touchScrollLast = null;
        touchScrollMoved = false;
        pendingUiTouchScrollDelta = 0;
        requestFrame();
        return;
      }
      if (ignoredTouchPointers.delete(event.pointerId)) {
        if (activeTouchPoints.size === 0) ignoredTouchPointers.clear();
        return;
      }
    }
    const button = activePointerButtons.get(event.pointerId) ?? (event.pointerType === "touch" ? -1 : mapButton(event.button));
    if (button >= 0) wasm.loomis_editor_pointer_up(p.x, p.y, button);
    activePointerButtons.delete(event.pointerId);
    requestFrame();
  });

  window.addEventListener("pointercancel", (event) => {
    if (!ready) return;
    const p = canvasPoint(event);
    if (event.pointerType === "touch") {
      activeTouchPoints.delete(event.pointerId);
      if (touchGestureActive) {
        if (activeTouchPoints.size === 0) {
          touchGestureActive = false;
          ignoredTouchPointers.clear();
        }
        requestFrame();
        return;
      }
      if (touchPanPointerId === event.pointerId) {
        wasm.loomis_editor_touch_pan_end();
        touchPanPointerId = null;
        touchPanStart = null;
        touchPanMoved = false;
        requestFrame();
        return;
      }
      if (touchOrbitPointerId === event.pointerId) {
        wasm.loomis_editor_touch_orbit_end();
        touchOrbitPointerId = null;
        touchOrbitStart = null;
        touchOrbitMoved = false;
        requestFrame();
        return;
      }
      if (touchScrollPointerId === event.pointerId) {
        pendingUiTouchScrollDelta = 0;
        wasm.loomis_editor_touch_scroll_end();
        touchScrollPointerId = null;
        touchScrollStart = null;
        touchScrollLast = null;
        touchScrollMoved = false;
        requestFrame();
        return;
      }
      if (ignoredTouchPointers.delete(event.pointerId)) {
        if (activeTouchPoints.size === 0) ignoredTouchPointers.clear();
        return;
      }
    }
    const button = activePointerButtons.get(event.pointerId) ?? (event.pointerType === "touch" ? -1 : mapButton(event.button));
    if (button >= 0) wasm.loomis_editor_pointer_up(p.x, p.y, button);
    activePointerButtons.delete(event.pointerId);
    requestFrame();
  });

  canvas.addEventListener("pointerleave", () => {
    if (!ready) return;
    wasm.loomis_editor_pointer_leave();
    requestFrame();
  });

  canvas.addEventListener("contextmenu", (event) => event.preventDefault());

  canvas.addEventListener(
    "wheel",
    (event) => {
      if (!ready) return;
      event.preventDefault();
      const wheelUnit =
        event.deltaMode === 1 ? 33 : event.deltaMode === 2 ? Math.max(window.innerHeight, 1) : 1;
      wasm.loomis_editor_wheel(event.deltaX * wheelUnit, event.deltaY * wheelUnit);
      requestFrame();
    },
    { passive: false },
  );

  window.addEventListener("keydown", (event) => {
    if (!ready) return;
    if (event.isComposing) return;
    const key = mapKey(event);
    const modifiers = mapModifiers(event);
    const pressed = (event.key || "").toLowerCase();
    if ((event.ctrlKey || event.metaKey) && !event.altKey && pressed === "v") {
      event.preventDefault();
      void pasteFromClipboard(modifiers);
      return;
    }
    const printable =
      event.key.length === 1 && !event.ctrlKey && !event.metaKey && !event.altKey;

    if (key !== 0 && !printable) {
      event.preventDefault();
      wasm.loomis_editor_key_down(key, modifiers);
      syncImeInput();
      requestFrame();
    } else if (printable) {
      event.preventDefault();
      const codepoint = event.key.codePointAt(0);
      if (codepoint !== undefined) wasm.loomis_editor_text_input_codepoint(codepoint);
      syncImeInput();
      requestFrame();
    }
  });

  window.addEventListener("keyup", (event) => {
    if (!ready) return;
    const key = mapKey(event);
    if (key !== 0) {
      wasm.loomis_editor_key_up(key, mapModifiers(event));
      requestFrame();
    }
  });

  window.addEventListener("paste", (event) => {
    if (!ready || event.isComposing) return;
    const text = event.clipboardData ? event.clipboardData.getData("text/plain") : "";
    event.preventDefault();
    clipboardCache = text || "";
    if (text) sendEngineText(text);
    syncImeInput();
    requestFrame();
  });

  window.addEventListener("resize", resize);
  if ("ResizeObserver" in window) new ResizeObserver(resize).observe(canvas);

  function allocAndSet(source) {
    const size = Math.max(source.length, 1);
    const pointer = wasm.loomis_alloc(size);
    if (!pointer) throw new Error("could not allocate wasm buffer");
    if (source.length > 0) new Uint8Array(memory.buffer, pointer, source.length).set(source);
    return { pointer, size };
  }

  let scriptPaths = new Map();
  let scriptRelativePaths = new Map();
  let projectTextureEntries = [];
  let projectModelEntries = [];
  let projectMeshEntries = [];

  function parseProjectManifest(text) {
    const scenes = [];
    const scripts = [];
    const textures = [];
    const models = [];
    const meshes = [];
    const tilesets = [];
    const tilemaps = [];
    const baseName = (path) => {
      const name = path.split("/").pop() || path;
      const dot = name.lastIndexOf(".");
      return dot > 0 ? name.slice(0, dot) : name;
    };
    for (const rawLine of text.split("\n")) {
      const line = rawLine.split("#")[0].trim();
      if (!line) continue;
      const equals = line.indexOf("=");
      if (equals < 0) continue;
      const key = line.slice(0, equals).trim();
      const value = line.slice(equals + 1).trim();
      if (!value) continue;
      if (key === "scene") {
        scenes.push(value);
      } else if (key === "script") {
        const inner = value.indexOf("=");
        if (inner >= 0) {
          const name = value.slice(0, inner).trim();
          const path = value.slice(inner + 1).trim();
          if (name && path) scripts.push({ name, path });
        } else {
          scripts.push({ name: baseName(value), path: value });
        }
      } else if (key === "texture") {
        const inner = value.indexOf("=");
        if (inner >= 0) {
          const name = value.slice(0, inner).trim();
          const path = value.slice(inner + 1).trim();
          if (name && path) textures.push({ name, path });
        }
      } else if (key === "model") {
        const inner = value.indexOf("=");
        if (inner >= 0) {
          const name = value.slice(0, inner).trim();
          const path = value.slice(inner + 1).trim();
          if (name && path) models.push({ name, path });
        }
      } else if (key === "tileset") {
        const inner = value.indexOf("=");
        if (inner >= 0) {
          const name = value.slice(0, inner).trim();
          const path = value.slice(inner + 1).trim();
          if (name && path) tilesets.push({ name, path });
        }
      } else if (key === "tilemap") {
        const inner = value.indexOf("=");
        if (inner >= 0) {
          const name = value.slice(0, inner).trim();
          const path = value.slice(inner + 1).trim();
          if (name && path) tilemaps.push({ name, path });
        }
      } else if (key === "mesh") {
        const bar = value.indexOf("|");
        const assetValue = (bar >= 0 ? value.slice(0, bar) : value).trim();
        const optionsText = bar >= 0 ? value.slice(bar + 1).trim() : "";
        const inner = assetValue.indexOf("=");
        if (inner >= 0) {
          const name = assetValue.slice(0, inner).trim();
          const path = assetValue.slice(inner + 1).trim();
          let scale = 1;
          let fit = 0;
          if (optionsText) {
            const eq = optionsText.indexOf("=");
            if (eq >= 0) {
              const optionKey = optionsText.slice(0, eq).trim();
              const optionValue = Number(optionsText.slice(eq + 1).trim());
              if (Number.isFinite(optionValue) && optionValue > 0) {
                if (optionKey === "fit") fit = optionValue;
                else if (optionKey === "scale") scale = optionValue;
              }
            }
          }
          if (name && path) meshes.push({ name, path, scale, fit });
        }
      }
    }
    return { scenes, scripts, textures, models, meshes, tilesets, tilemaps };
  }

  function notifyHostStatus(message) {
    if (!wasm || !ready) return;
    const textBytes = encoder.encode(message);
    const pointer = wasm.loomis_alloc(Math.max(textBytes.length, 1));
    if (!pointer) return;
    if (textBytes.length > 0) new Uint8Array(memory.buffer, pointer, textBytes.length).set(textBytes);
    wasm.loomis_editor_host_status(pointer, textBytes.length);
    wasm.loomis_free(pointer, Math.max(textBytes.length, 1));
    requestFrame();
  }

  function notifyWriteResult(relative, ok) {
    if (!wasm || !ready) return;
    const pathBytes = encoder.encode(relative);
    const pointer = wasm.loomis_alloc(Math.max(pathBytes.length, 1));
    if (!pointer) return;
    if (pathBytes.length > 0) new Uint8Array(memory.buffer, pointer, pathBytes.length).set(pathBytes);
    wasm.loomis_editor_write_result(pointer, pathBytes.length, ok ? 1 : 0);
    wasm.loomis_free(pointer, Math.max(pathBytes.length, 1));
    requestFrame();
  }

  async function readDirectoryFile(root, relativePath) {
    const parts = relativePath.split("/").filter((part) => part.length > 0);
    if (parts.length === 0) throw new Error("empty path");
    let directory = root;
    for (let index = 0; index < parts.length - 1; index += 1) {
      directory = await directory.getDirectoryHandle(parts[index]);
    }
    const handle = await directory.getFileHandle(parts[parts.length - 1]);
    const file = await handle.getFile();
    return new Uint8Array(await file.arrayBuffer());
  }

  async function writeDirectoryFile(root, relativePath, data) {
    const parts = relativePath.split("/").filter((part) => part.length > 0);
    if (parts.length === 0) throw new Error("empty path");
    let directory = root;
    for (let index = 0; index < parts.length - 1; index += 1) {
      directory = await directory.getDirectoryHandle(parts[index], { create: true });
    }
    const handle = await directory.getFileHandle(parts[parts.length - 1], { create: true });
    const writable = await handle.createWritable();
    await writable.write(data);
    await writable.close();
  }

  let handleDbPromise = null;
  function openHandleDb() {
    if (!handleDbPromise) {
      handleDbPromise = new Promise((resolve, reject) => {
        const request = indexedDB.open("loomis-editor", 1);
        request.onupgradeneeded = () => {
          const db = request.result;
          if (!db.objectStoreNames.contains("handles")) db.createObjectStore("handles");
        };
        request.onsuccess = () => resolve(request.result);
        request.onerror = () => reject(request.error);
      });
    }
    return handleDbPromise;
  }

  async function storeDirectoryHandle(handle) {
    if (!("indexedDB" in window)) return;
    try {
      const db = await openHandleDb();
      await new Promise((resolve, reject) => {
        const tx = db.transaction("handles", "readwrite");
        tx.objectStore("handles").put(handle, "project");
        tx.oncomplete = () => resolve();
        tx.onerror = () => reject(tx.error);
      });
    } catch (error) {
      console.warn("[loomis] could not persist folder handle", error);
    }
  }

  async function loadStoredDirectoryHandle() {
    if (!("indexedDB" in window)) return null;
    try {
      const db = await openHandleDb();
      return await new Promise((resolve) => {
        const tx = db.transaction("handles", "readonly");
        const request = tx.objectStore("handles").get("project");
        request.onsuccess = () => resolve(request.result || null);
        request.onerror = () => resolve(null);
      });
    } catch {
      return null;
    }
  }

  function preloadProjectData(manifestBytes, sceneEntries, scriptEntries, textureEntries, modelEntries, meshEntries, tileEntries) {
    wasm.loomis_editor_preload_reset();
    {
      const manifest = allocAndSet(manifestBytes);
      const ok = wasm.loomis_editor_preload_manifest(manifest.pointer, manifestBytes.length);
      wasm.loomis_free(manifest.pointer, manifest.size);
      if (!ok) throw new Error("could not preload project manifest");
    }
    for (const entry of sceneEntries) {
      const pathBytes = encoder.encode(entry.path);
      const path = allocAndSet(pathBytes);
      const scene = allocAndSet(entry.bytes);
      const ok = wasm.loomis_editor_preload_scene(path.pointer, pathBytes.length, scene.pointer, entry.bytes.length);
      wasm.loomis_free(path.pointer, path.size);
      wasm.loomis_free(scene.pointer, scene.size);
      if (!ok) throw new Error(`could not preload scene ${entry.path}`);
    }
    for (const entry of scriptEntries) {
      const nameBytes = encoder.encode(entry.name);
      const pathBytes = encoder.encode(entry.path);
      const name = allocAndSet(nameBytes);
      const path = allocAndSet(pathBytes);
      const source = allocAndSet(entry.source);
      const ok = wasm.loomis_editor_preload_script(
        name.pointer, nameBytes.length,
        path.pointer, pathBytes.length,
        source.pointer, entry.source.length,
      );
      wasm.loomis_free(name.pointer, name.size);
      wasm.loomis_free(path.pointer, path.size);
      wasm.loomis_free(source.pointer, source.size);
      if (!ok) throw new Error(`could not preload script ${entry.name}`);
    }
    for (const entry of textureEntries) {
      const nameBytes = encoder.encode(entry.name);
      const pathBytes = encoder.encode(entry.path);
      const name = allocAndSet(nameBytes);
      const path = allocAndSet(pathBytes);
      const data = allocAndSet(entry.bytes);
      const ok = wasm.loomis_editor_preload_texture(
        name.pointer, nameBytes.length,
        path.pointer, pathBytes.length,
        data.pointer, entry.bytes.length,
      );
      wasm.loomis_free(name.pointer, name.size);
      wasm.loomis_free(path.pointer, path.size);
      wasm.loomis_free(data.pointer, data.size);
      if (!ok) throw new Error(`could not preload texture ${entry.name}`);
    }
    for (const entry of modelEntries) {
      const nameBytes = encoder.encode(entry.name);
      const pathBytes = encoder.encode(entry.path);
      const name = allocAndSet(nameBytes);
      const path = allocAndSet(pathBytes);
      const data = allocAndSet(entry.bytes);
      const ok = wasm.loomis_editor_preload_model(
        name.pointer, nameBytes.length,
        path.pointer, pathBytes.length,
        data.pointer, entry.bytes.length,
      );
      wasm.loomis_free(name.pointer, name.size);
      wasm.loomis_free(path.pointer, path.size);
      wasm.loomis_free(data.pointer, data.size);
      if (!ok) throw new Error(`could not preload model definition ${entry.name}`);
    }
    for (const entry of meshEntries) {
      const nameBytes = encoder.encode(entry.name);
      const pathBytes = encoder.encode(entry.path);
      const name = allocAndSet(nameBytes);
      const path = allocAndSet(pathBytes);
      const data = allocAndSet(entry.bytes);
      const ok = wasm.loomis_editor_preload_mesh(
        name.pointer, nameBytes.length,
        path.pointer, pathBytes.length,
        data.pointer, entry.bytes.length,
        entry.scale, entry.fit || 0,
      );
      wasm.loomis_free(name.pointer, name.size);
      wasm.loomis_free(path.pointer, path.size);
      wasm.loomis_free(data.pointer, data.size);
      if (!ok) throw new Error(`could not preload mesh ${entry.name}`);
    }
    for (const entry of tileEntries || []) {
      const nameBytes = encoder.encode(entry.name);
      const pathBytes = encoder.encode(entry.path);
      const name = allocAndSet(nameBytes);
      const path = allocAndSet(pathBytes);
      const data = allocAndSet(entry.bytes);
      const ok = wasm.loomis_editor_preload_tile(
        name.pointer, nameBytes.length,
        path.pointer, pathBytes.length,
        data.pointer, entry.bytes.length,
      );
      wasm.loomis_free(name.pointer, name.size);
      wasm.loomis_free(path.pointer, path.size);
      wasm.loomis_free(data.pointer, data.size);
      if (!ok) throw new Error(`could not preload tile ${entry.name}`);
    }
  }

  function seedProjectSnapshots(scriptEntries, textureEntries, modelEntries, meshEntries, tileEntries) {
    projectSnapshots = new Map();
    for (const entry of scriptEntries || []) projectSnapshots.set(entry.path, new Uint8Array(entry.source));
    for (const entry of textureEntries || []) projectSnapshots.set(entry.path, new Uint8Array(entry.bytes));
    for (const entry of modelEntries || []) projectSnapshots.set(entry.path, new Uint8Array(entry.bytes));
    for (const entry of meshEntries || []) projectSnapshots.set(entry.path, new Uint8Array(entry.bytes));
    for (const entry of tileEntries || []) projectSnapshots.set(entry.path, new Uint8Array(entry.bytes));
  }

  function seedProjectFileMap(manifestBytes, sceneEntries, scriptEntries, textureEntries, modelEntries, meshEntries, tileEntries) {
    const next = new Map();
    if (manifestBytes) next.set("loomis.project", new Uint8Array(manifestBytes));
    for (const entry of sceneEntries || []) next.set(entry.path, new Uint8Array(entry.bytes));
    for (const entry of scriptEntries || []) next.set(entry.path, new Uint8Array(entry.source));
    for (const entry of textureEntries || []) next.set(entry.path, new Uint8Array(entry.bytes));
    for (const entry of modelEntries || []) next.set(entry.path, new Uint8Array(entry.bytes));
    for (const entry of meshEntries || []) next.set(entry.path, new Uint8Array(entry.bytes));
    for (const entry of tileEntries || []) next.set(entry.path, new Uint8Array(entry.bytes));
    projectFileMap = next;
  }

  function projectDataFromFileMap(map) {
    const manifestBytes = map.get("loomis.project");
    if (!manifestBytes) throw new Error("missing loomis.project");
    const manifestText = decoder.decode(manifestBytes);
    const project = parseProjectManifest(manifestText);
    if (project.scenes.length === 0) throw new Error("loomis.project declares no scenes");
    const bytesFor = (relative) => map.has(relative) ? map.get(relative) : new Uint8Array(0);
    const sceneEntries = project.scenes.map((scenePath) => ({ path: scenePath, bytes: bytesFor(scenePath) }));
    const scriptEntries = project.scripts.map((script) => ({
      name: script.name,
      path: script.path,
      source: bytesFor(script.path),
    }));
    const textureEntries = (project.textures || []).map((texture) => ({
      name: texture.name,
      path: texture.path,
      bytes: bytesFor(texture.path),
    }));
    const modelEntries = (project.models || []).map((model) => ({
      name: model.name,
      path: model.path,
      bytes: bytesFor(model.path),
    }));
    const meshEntries = (project.meshes || []).map((mesh) => ({
      name: mesh.name,
      path: mesh.path,
      bytes: bytesFor(mesh.path),
      scale: mesh.scale,
      fit: mesh.fit,
    }));
    const tileEntries = (project.tilesets || []).concat(project.tilemaps || []).map((tile) => ({
      name: tile.name,
      path: tile.path,
      bytes: bytesFor(tile.path),
    }));
    return {
      manifestBytes,
      manifestText,
      project,
      sceneEntries,
      scriptEntries,
      textureEntries,
      modelEntries,
      meshEntries,
      tileEntries,
    };
  }

  async function readProjectDataFromDirectory(handle) {
    const manifestBytes = await readDirectoryFile(handle, "loomis.project");
    const map = new Map();
    map.set("loomis.project", manifestBytes);
    const project = parseProjectManifest(decoder.decode(manifestBytes));
    if (project.scenes.length === 0) throw new Error("loomis.project declares no scenes");
    const readOrEmpty = async (relative) => {
      try {
        return await readDirectoryFile(handle, relative);
      } catch {
        return new Uint8Array(0);
      }
    };
    for (const scenePath of project.scenes) map.set(scenePath, await readOrEmpty(scenePath));
    for (const script of project.scripts) map.set(script.path, await readOrEmpty(script.path));
    for (const texture of project.textures || []) map.set(texture.path, await readOrEmpty(texture.path));
    for (const model of project.models || []) map.set(model.path, await readOrEmpty(model.path));
    for (const mesh of project.meshes || []) map.set(mesh.path, await readOrEmpty(mesh.path));
    for (const tile of (project.tilesets || []).concat(project.tilemaps || [])) map.set(tile.path, await readOrEmpty(tile.path));
    return projectDataFromFileMap(map);
  }

  function applyProjectData(data) {
    preloadProjectData(
      data.manifestBytes,
      data.sceneEntries,
      data.scriptEntries,
      data.textureEntries,
      data.modelEntries,
      data.meshEntries,
      data.tileEntries,
    );
    if (!wasm.loomis_editor_reopen_project()) {
      const message = readEngineStringAt(
        wasm.loomis_editor_error_pointer(),
        wasm.loomis_editor_error_length(),
      );
      throw new Error(message || "reopen failed");
    }
    scriptPaths = new Map(data.scriptEntries.map((entry) => [entry.name, entry.path]));
    scriptRelativePaths = new Map(data.scriptEntries.map((entry) => [entry.name, entry.path]));
    projectTextureEntries = data.textureEntries;
    projectModelEntries = data.modelEntries;
    projectMeshEntries = data.meshEntries;
    seedProjectSnapshots(data.scriptEntries, data.textureEntries, data.modelEntries, data.meshEntries, data.tileEntries);
    seedProjectFileMap(
      data.manifestBytes,
      data.sceneEntries,
      data.scriptEntries,
      data.textureEntries,
      data.modelEntries,
      data.meshEntries,
      data.tileEntries,
    );
  }

  async function connectProjectDirectory(handle) {
    if (!ready || !wasm || !handle) return false;
    try {
      const data = await readProjectDataFromDirectory(handle);
      applyProjectData(data);
      projectDirectoryHandle = handle;
      projectDirectoryName = handle.name || "project";
      fallbackActive = false;
      storedDirectoryHandle = handle;
      await storeDirectoryHandle(handle);
      notifyHostStatus(`Opened folder ${projectDirectoryName}`);
      requestFrame();
      return true;
    } catch (error) {
      console.error("[loomis] open project folder failed", error);
      notifyHostStatus(`Open folder failed: ${(error && error.message) || error}`);
      return false;
    }
  }

  async function pickProjectFolder() {
    try {
      if (!("showDirectoryPicker" in window)) {
        notifyHostStatus("File System Access API unavailable; use Import Files or Download ZIP");
        return;
      }
      let handle = null;
      if (storedDirectoryHandle) {
        try {
          const options = { mode: "readwrite" };
          let permission = await storedDirectoryHandle.queryPermission(options);
          if (permission === "prompt") permission = await storedDirectoryHandle.requestPermission(options);
          if (permission === "granted") handle = storedDirectoryHandle;
        } catch {
          handle = null;
        }
      }
      if (!handle) {
        handle = await window.showDirectoryPicker({ id: "loomis-project", mode: "readwrite" });
      }
      if (handle) await connectProjectDirectory(handle);
    } catch (error) {
      if (error && error.name === "AbortError") {
        notifyHostStatus("Folder selection cancelled");
        return;
      }
      console.error("[loomis] folder picker failed", error);
      notifyHostStatus(`Folder picker failed: ${(error && error.message) || error}`);
    }
  }

  async function tryReconnectStoredFolder() {
    if (!ready) return false;
    storedDirectoryHandle = await loadStoredDirectoryHandle();
    if (!storedDirectoryHandle) return false;
    try {
      const permission = await storedDirectoryHandle.queryPermission({ mode: "readwrite" });
      if (permission === "granted") {
        await connectProjectDirectory(storedDirectoryHandle);
      } else {
        notifyHostStatus("Stored project folder ready — press Connect Folder to reconnect");
      }
      return true;
    } catch {
      storedDirectoryHandle = null;
      return false;
    }
  }

  async function clearStoredDirectoryHandle() {
    if (!("indexedDB" in window)) return;
    try {
      const db = await openHandleDb();
      await new Promise((resolve) => {
        const tx = db.transaction("handles", "readwrite");
        tx.objectStore("handles").delete("project");
        tx.oncomplete = () => resolve();
        tx.onerror = () => resolve();
      });
    } catch {
      // Best-effort cleanup.
    }
  }

  function getFallbackDirectory() {
    if (!navigator.storage || !navigator.storage.getDirectory) return Promise.resolve(null);
    if (!fallbackDirPromise) {
      fallbackDirPromise = (async () => {
        try {
          const root = await navigator.storage.getDirectory();
          return await root.getDirectoryHandle("loomis-fallback-project", { create: true });
        } catch {
          return null;
        }
      })();
    }
    return fallbackDirPromise;
  }

  async function resetFallbackDirectory() {
    fallbackInitialized = false;
    fallbackDirPromise = null;
    return getFallbackDirectory();
  }

  let fallbackWriteChain = Promise.resolve();
  function persistFallbackWrite(relative, copy) {
    const task = fallbackWriteChain.then(async () => {
      const dir = await getFallbackDirectory();
      if (!dir) return true;
      if (!fallbackInitialized) {
        for (const [path, data] of projectFileMap) {
          await writeDirectoryFile(dir, path, data);
        }
        fallbackInitialized = true;
      } else {
        await writeDirectoryFile(dir, relative, copy);
      }
      return true;
    });
    fallbackWriteChain = task.then(() => true, () => true);
    return task;
  }

  async function tryLoadFallbackProject() {
    if (!ready || !wasm) return false;
    await fallbackWriteChain.catch(() => {});
    const dir = await getFallbackDirectory();
    if (!dir) return false;
    let data = null;
    try {
      data = await readProjectDataFromDirectory(dir);
    } catch {
      return false;
    }
    if (!data) return false;
    try {
      applyProjectData(data);
      projectDirectoryHandle = null;
      projectDirectoryName = "browser storage";
      fallbackActive = true;
      fallbackInitialized = true;
      notifyHostStatus(`Opened browser storage project (${projectFileMap.size} files)`);
      requestFrame();
      return true;
    } catch (error) {
      console.error("[loomis] browser storage project failed", error);
      return false;
    }
  }

  async function importProjectFileMap(map) {
    const data = projectDataFromFileMap(map);
    await fallbackWriteChain.catch(() => {});
    const dir = await resetFallbackDirectory();
    fallbackWriteChain = Promise.resolve();
    applyProjectData(data);
    projectDirectoryHandle = null;
    projectDirectoryName = "browser storage";
    storedDirectoryHandle = null;
    fallbackActive = true;
    await clearStoredDirectoryHandle();
    if (dir) {
      for (const [path, dataBytes] of projectFileMap) {
        await writeDirectoryFile(dir, path, dataBytes);
      }
      fallbackInitialized = true;
    }
    notifyHostStatus(`Opened ${projectFileMap.size} project files`);
    requestFrame();
    return true;
  }

  function pickProjectFiles() {
    if (!ready) return 0;
    const input = document.createElement("input");
    input.type = "file";
    input.multiple = true;
    input.webkitdirectory = true;
    input.setAttribute("aria-hidden", "true");
    input.style.display = "none";
    input.addEventListener("change", () => {
      const files = Array.from(input.files || []);
      input.remove();
      if (files.length === 0) return;
      void (async () => {
        try {
          const raw = files.map((file) => ({
            file,
            relative: file.webkitRelativePath || file.name,
          }));
          const roots = new Set(raw.map((entry) => entry.relative.split("/")[0]));
          const stripRoot = roots.size === 1 && raw.every((entry) => entry.relative.includes("/"));
          const map = new Map();
          for (const entry of raw) {
            const key = stripRoot ? entry.relative.slice(entry.relative.indexOf("/") + 1) : entry.relative;
            map.set(key, new Uint8Array(await entry.file.arrayBuffer()));
          }
          await importProjectFileMap(map);
        } catch (error) {
          console.error("[loomis] import project files failed", error);
          notifyHostStatus(`Import failed: ${(error && error.message) || error}`);
        }
      })();
    });
    document.body.appendChild(input);
    input.click();
    return 1;
  }

  let crcTable = null;
  function crc32(data) {
    if (!crcTable) {
      crcTable = new Uint32Array(256);
      for (let n = 0; n < 256; n += 1) {
        let value = n;
        for (let k = 0; k < 8; k += 1) value = value & 1 ? 0xedb88320 ^ (value >>> 1) : value >>> 1;
        crcTable[n] = value >>> 0;
      }
    }
    let crc = 0xffffffff;
    for (let index = 0; index < data.length; index += 1) {
      crc = crcTable[(crc ^ data[index]) & 0xff] ^ (crc >>> 8);
    }
    return (crc ^ 0xffffffff) >>> 0;
  }

  function buildProjectZip(files) {
    const entries = Array.from(files.entries())
      .filter(([, data]) => data && data.length !== undefined)
      .sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
    const now = new Date();
    const dosTime = ((now.getHours() & 0x1f) << 11) | ((now.getMinutes() & 0x3f) << 5) | ((now.getSeconds() >> 1) & 0x1f);
    const dosDate = (((Math.max(now.getFullYear(), 1980) - 1980) & 0x7f) << 9) | (((now.getMonth() + 1) & 0x0f) << 5) | (now.getDate() & 0x1f);
    const localParts = [];
    const centralParts = [];
    let offset = 0;
    for (const [name, rawData] of entries) {
      const data = rawData instanceof Uint8Array ? rawData : new Uint8Array(rawData);
      const nameBytes = encoder.encode(name);
      const crc = crc32(data);
      const local = new Uint8Array(30 + nameBytes.length);
      const localView = new DataView(local.buffer);
      localView.setUint32(0, 0x04034b50, true);
      localView.setUint16(4, 20, true);
      localView.setUint16(6, 0x0800, true);
      localView.setUint16(8, 0, true);
      localView.setUint16(10, dosTime, true);
      localView.setUint16(12, dosDate, true);
      localView.setUint32(14, crc, true);
      localView.setUint32(18, data.length, true);
      localView.setUint32(22, data.length, true);
      localView.setUint16(26, nameBytes.length, true);
      localView.setUint16(28, 0, true);
      local.set(nameBytes, 30);
      localParts.push(local, data);

      const central = new Uint8Array(46 + nameBytes.length);
      const centralView = new DataView(central.buffer);
      centralView.setUint32(0, 0x02014b50, true);
      centralView.setUint16(4, 20, true);
      centralView.setUint16(6, 20, true);
      centralView.setUint16(8, 0x0800, true);
      centralView.setUint16(10, 0, true);
      centralView.setUint16(12, dosTime, true);
      centralView.setUint16(14, dosDate, true);
      centralView.setUint32(16, crc, true);
      centralView.setUint32(20, data.length, true);
      centralView.setUint32(24, data.length, true);
      centralView.setUint16(28, nameBytes.length, true);
      centralView.setUint16(30, 0, true);
      centralView.setUint16(32, 0, true);
      centralView.setUint16(34, 0, true);
      centralView.setUint16(36, 0, true);
      centralView.setUint32(38, 0, true);
      centralView.setUint32(42, offset, true);
      central.set(nameBytes, 46);
      centralParts.push(central);
      offset += local.length + data.length;
    }
    const centralOffset = offset;
    let centralSize = 0;
    for (const part of centralParts) centralSize += part.length;
    const eocd = new Uint8Array(22);
    const eocdView = new DataView(eocd.buffer);
    eocdView.setUint32(0, 0x06054b50, true);
    eocdView.setUint16(4, 0, true);
    eocdView.setUint16(6, 0, true);
    eocdView.setUint16(8, entries.length, true);
    eocdView.setUint16(10, entries.length, true);
    eocdView.setUint32(12, centralSize, true);
    eocdView.setUint32(16, centralOffset, true);
    eocdView.setUint16(20, 0, true);
    const total = offset + centralSize + eocd.length;
    const zip = new Uint8Array(total);
    let cursor = 0;
    for (const part of [...localParts, ...centralParts, eocd]) {
      zip.set(part, cursor);
      cursor += part.length;
    }
    return zip;
  }

  function downloadProjectArchive() {
    if (projectFileMap.size === 0) return 0;
    const zip = buildProjectZip(projectFileMap);
    const blob = new Blob([zip], { type: "application/zip" });
    const url = URL.createObjectURL(blob);
    const anchor = document.createElement("a");
    anchor.href = url;
    anchor.download = "loomis-project.zip";
    anchor.style.display = "none";
    document.body.appendChild(anchor);
    anchor.click();
    anchor.remove();
    window.setTimeout(() => URL.revokeObjectURL(url), 1000);
    return projectFileMap.size;
  }

  async function readActiveProjectFile(relative) {
    if (projectDirectoryHandle) {
      try {
        return await readDirectoryFile(projectDirectoryHandle, relative);
      } catch {
        return null;
      }
    }
    if (fallbackActive) {
      try {
        const dir = await getFallbackDirectory();
        if (dir) return await readDirectoryFile(dir, relative);
      } catch {
        return null;
      }
    }
    if (!httpProjectBase) return null;
    try {
      const url = new URL(relative, httpProjectBase);
      url.searchParams.set("t", String(Date.now()));
      const response = await fetch(url, { cache: "no-store" });
      if (!response.ok) return null;
      return new Uint8Array(await response.arrayBuffer());
    } catch {
      return null;
    }
  }

  async function startProjectWatchers() {
    const params = new URLSearchParams(window.location.search);
    if (params.get("hot") === "0") return;
    let polling = false;
    const poll = async () => {
      if (polling) return;
      polling = true;
      try {
        for (const name of wasmScriptNames()) {
          const relative = scriptRelativePaths.get(name);
          if (!relative) continue;
          const data = await readActiveProjectFile(relative);
          if (!data) continue;
          const previous = projectSnapshots.get(relative);
          if (previous && bytesEqual(data, previous)) continue;
          if (reloadWasmScript(name, decoder.decode(data))) {
            console.info(`[loomis] hot reloaded script ${relative}`);
          } else {
            console.warn(`[loomis] script ${name} reload failed; keeping previous context`);
          }
          projectSnapshots.set(relative, data);
        }
        for (const entry of projectModelEntries || []) {
          const data = await readActiveProjectFile(entry.path);
          if (!data) continue;
          const previous = projectSnapshots.get(entry.path);
          if (previous && bytesEqual(data, previous)) continue;
          if (reloadWasmModel(entry.name, data)) {
            console.info(`[loomis] hot reloaded model definition ${entry.path}`);
          }
          projectSnapshots.set(entry.path, data);
        }
        for (const entry of projectTextureEntries || []) {
          const data = await readActiveProjectFile(entry.path);
          if (!data) continue;
          const previous = projectSnapshots.get(entry.path);
          if (previous && bytesEqual(data, previous)) continue;
          if (reloadWasmTexture(entry.path, data)) {
            console.info(`[loomis] hot reloaded texture ${entry.path}`);
          }
          projectSnapshots.set(entry.path, data);
        }
        for (const entry of projectMeshEntries || []) {
          const data = await readActiveProjectFile(entry.path);
          if (!data) continue;
          const previous = projectSnapshots.get(entry.path);
          if (previous && bytesEqual(data, previous)) continue;
          if (reloadWasmMesh(entry.path, data)) {
            console.info(`[loomis] hot reloaded mesh ${entry.path}`);
          }
          projectSnapshots.set(entry.path, data);
        }
      } finally {
        polling = false;
      }
      setTimeout(poll, 600);
    };
    setTimeout(poll, 600);
  }

  function wasmScriptNames() {
    if (!wasm) return [];
    const count = wasm.loomis_script_count();
    const names = [];
    for (let index = 0; index < count; index += 1) {
      const pointer = wasm.loomis_script_name_pointer(index);
      const length = wasm.loomis_script_name_length(index);
      if (!pointer || !length) continue;
      names.push(decoder.decode(new Uint8Array(memory.buffer, pointer, length)));
    }
    return names;
  }

  function reloadWasmScript(name, source) {
    if (!wasm) return false;
    const nameBytes = encoder.encode(name);
    const sourceBytes = encoder.encode(source);
    const nameSize = Math.max(nameBytes.length, 1);
    const sourceSize = Math.max(sourceBytes.length, 1);
    const namePointer = wasm.loomis_alloc(nameSize);
    const sourcePointer = wasm.loomis_alloc(sourceSize);
    if (!namePointer || !sourcePointer) {
      if (namePointer) wasm.loomis_free(namePointer, nameSize);
      if (sourcePointer) wasm.loomis_free(sourcePointer, sourceSize);
      return false;
    }
    if (nameBytes.length > 0) new Uint8Array(memory.buffer, namePointer, nameBytes.length).set(nameBytes);
    if (sourceBytes.length > 0) new Uint8Array(memory.buffer, sourcePointer, sourceBytes.length).set(sourceBytes);
    const result = wasm.loomis_reload_script(namePointer, nameBytes.length, sourcePointer, sourceBytes.length);
    wasm.loomis_free(namePointer, nameSize);
    wasm.loomis_free(sourcePointer, sourceSize);
    if (ready) requestFrame();
    return result !== 0;
  }

  function bytesEqual(a, b) {
    if (!a || !b || a.length !== b.length) return false;
    for (let i = 0; i < a.length; i += 1) if (a[i] !== b[i]) return false;
    return true;
  }

  function reloadWasmModel(name, sourceBytes) {
    if (!wasm) return false;
    const nameBytes = encoder.encode(name);
    const nameSize = Math.max(nameBytes.length, 1);
    const sourceSize = Math.max(sourceBytes.length, 1);
    const namePointer = wasm.loomis_alloc(nameSize);
    const sourcePointer = wasm.loomis_alloc(sourceSize);
    if (!namePointer || !sourcePointer) {
      if (namePointer) wasm.loomis_free(namePointer, nameSize);
      if (sourcePointer) wasm.loomis_free(sourcePointer, sourceSize);
      return false;
    }
    new Uint8Array(memory.buffer, namePointer, nameBytes.length).set(nameBytes);
    new Uint8Array(memory.buffer, sourcePointer, sourceBytes.length).set(sourceBytes);
    const result = wasm.loomis_reload_model_def(namePointer, nameBytes.length, sourcePointer, sourceBytes.length);
    wasm.loomis_free(namePointer, nameSize);
    wasm.loomis_free(sourcePointer, sourceSize);
    if (ready) requestFrame();
    return result !== 0;
  }

  function reloadWasmMesh(path, bytes) {
    if (!wasm) return false;
    const pathBytes = encoder.encode(path);
    const pathSize = Math.max(pathBytes.length, 1);
    const dataSize = Math.max(bytes.length, 1);
    const pathPointer = wasm.loomis_alloc(pathSize);
    const dataPointer = wasm.loomis_alloc(dataSize);
    if (!pathPointer || !dataPointer) {
      if (pathPointer) wasm.loomis_free(pathPointer, pathSize);
      if (dataPointer) wasm.loomis_free(dataPointer, dataSize);
      return false;
    }
    new Uint8Array(memory.buffer, pathPointer, pathBytes.length).set(pathBytes);
    new Uint8Array(memory.buffer, dataPointer, bytes.length).set(bytes);
    const result = wasm.loomis_reload_mesh(pathPointer, pathBytes.length, dataPointer, bytes.length);
    wasm.loomis_free(pathPointer, pathSize);
    wasm.loomis_free(dataPointer, dataSize);
    if (ready) requestFrame();
    return result !== 0;
  }

  function reloadWasmTexture(path, bytes) {
    if (!wasm) return false;
    const pathBytes = encoder.encode(path);
    const pathSize = Math.max(pathBytes.length, 1);
    const dataSize = Math.max(bytes.length, 1);
    const pathPointer = wasm.loomis_alloc(pathSize);
    const dataPointer = wasm.loomis_alloc(dataSize);
    if (!pathPointer || !dataPointer) {
      if (pathPointer) wasm.loomis_free(pathPointer, pathSize);
      if (dataPointer) wasm.loomis_free(dataPointer, dataSize);
      return false;
    }
    new Uint8Array(memory.buffer, pathPointer, pathBytes.length).set(pathBytes);
    new Uint8Array(memory.buffer, dataPointer, bytes.length).set(bytes);
    const result = wasm.loomis_reload_texture(pathPointer, pathBytes.length, dataPointer, bytes.length);
    wasm.loomis_free(pathPointer, pathSize);
    wasm.loomis_free(dataPointer, dataSize);
    if (ready) requestFrame();
    return result !== 0;
  }

  async function start() {
    const { width, height, dpr } = backingSize();
    canvas.width = width;
    canvas.height = height;

    // Create the single WebGL2 context before Emscripten's facade attaches to the same canvas;
    // canvas.getContext("webgl2") then returns this same context. Stencil is enabled because
    // RmlUi's GL3 renderer uses stencil clipping.
    gl = canvas.getContext("webgl2", {
      alpha: false,
      antialias: !hasCoarsePointer(),
      depth: true,
      stencil: true,
      preserveDrawingBuffer: false,
      powerPreference: "high-performance",
    });
    if (!gl) {
      fatal("WebGL2 is required but this browser did not provide a context.");
      return;
    }

    try {
      const projectBase = new URL("./project/", window.location.href);
      httpProjectBase = projectBase;
      const [uiFactory, wasmResponse, fontResponse, manifestResponse] = await Promise.all([
        import("./editor_ui_web.mjs"),
        fetch("./loomis_editor.wasm"),
        fetch("./LatoLatin-Regular.ttf"),
        fetch(new URL("loomis.project", projectBase), { cache: "no-store" }),
      ]);
      if (!wasmResponse.ok) throw new Error(`wasm request failed: ${wasmResponse.status}`);
      if (!fontResponse.ok) throw new Error(`font request failed: ${fontResponse.status}`);
      if (!manifestResponse.ok) throw new Error(`manifest request failed: ${manifestResponse.status}`);

      const manifestText = await manifestResponse.text();
      const manifestBytes = encoder.encode(manifestText);
      const project = parseProjectManifest(manifestText);
      if (project.scenes.length === 0) throw new Error("loomis.project declares no scenes");
      const fetchProjectFile = async (relative) => {
        const response = await fetch(new URL(relative, projectBase), { cache: "no-store" });
        if (!response.ok) throw new Error(`project file request failed: ${relative} (${response.status})`);
        return new Uint8Array(await response.arrayBuffer());
      };
      const sceneEntries = [];
      for (const scenePath of project.scenes) {
        sceneEntries.push({ path: scenePath, bytes: await fetchProjectFile(scenePath) });
      }
      const scriptEntries = [];
      for (const script of project.scripts) {
        scriptPaths.set(script.name, script.path);
        scriptRelativePaths.set(script.name, script.path);
        let source = new Uint8Array(0);
        try {
          source = await fetchProjectFile(script.path);
        } catch {
          source = new Uint8Array(0);
        }
        scriptEntries.push({ name: script.name, path: script.path, source });
      }
      const textureEntries = [];
      for (const texture of project.textures || []) {
        let bytes = new Uint8Array(0);
        try {
          bytes = await fetchProjectFile(texture.path);
        } catch {
          bytes = new Uint8Array(0);
        }
        textureEntries.push({ name: texture.name, path: texture.path, bytes });
      }
      projectTextureEntries = textureEntries;
      const modelEntries = [];
      for (const model of project.models || []) {
        let bytes = new Uint8Array(0);
        try {
          bytes = await fetchProjectFile(model.path);
        } catch {
          bytes = new Uint8Array(0);
        }
        modelEntries.push({ name: model.name, path: model.path, bytes });
      }
      projectModelEntries = modelEntries;
      const meshEntries = [];
      for (const mesh of project.meshes || []) {
        let bytes = new Uint8Array(0);
        try {
          bytes = await fetchProjectFile(mesh.path);
        } catch {
          bytes = new Uint8Array(0);
        }
        meshEntries.push({ name: mesh.name, path: mesh.path, bytes, scale: mesh.scale, fit: mesh.fit });
      }
      projectMeshEntries = meshEntries;
      const tileEntries = [];
      for (const tile of (project.tilesets || []).concat(project.tilemaps || [])) {
        let tileBytes = new Uint8Array(0);
        try {
          tileBytes = await fetchProjectFile(tile.path);
        } catch {
          tileBytes = new Uint8Array(0);
        }
        tileEntries.push({ name: tile.name, path: tile.path, bytes: tileBytes });
      }
      seedProjectSnapshots(scriptEntries, textureEntries, modelEntries, meshEntries, tileEntries);
      seedProjectFileMap(manifestBytes, sceneEntries, scriptEntries, textureEntries, modelEntries, meshEntries, tileEntries);

      rml = await uiFactory.default({ canvas });
      const luauFactory = await import("./luau_web.mjs");
      luau = await luauFactory.default();
      installLuauHostCallbacks();

      const { instance } = await WebAssembly.instantiate(await wasmResponse.arrayBuffer(), {
        env: imports,
      });
      wasm = instance.exports;
      memory = wasm.memory;
      if (!memory) throw new Error("wasm module did not export memory");

      const fontBytes = new Uint8Array(await fontResponse.arrayBuffer());
      wasm.loomis_editor_preload_reset();
      {
        const manifest = allocAndSet(manifestBytes);
        const ok = wasm.loomis_editor_preload_manifest(manifest.pointer, manifestBytes.length);
        wasm.loomis_free(manifest.pointer, manifest.size);
        if (!ok) throw new Error("could not preload project manifest");
      }
      for (const entry of sceneEntries) {
        const pathBytes = encoder.encode(entry.path);
        const path = allocAndSet(pathBytes);
        const scene = allocAndSet(entry.bytes);
        const ok = wasm.loomis_editor_preload_scene(path.pointer, pathBytes.length, scene.pointer, entry.bytes.length);
        wasm.loomis_free(path.pointer, path.size);
        wasm.loomis_free(scene.pointer, scene.size);
        if (!ok) throw new Error(`could not preload scene ${entry.path}`);
      }
      for (const entry of scriptEntries) {
        const nameBytes = encoder.encode(entry.name);
        const pathBytes = encoder.encode(entry.path);
        const name = allocAndSet(nameBytes);
        const path = allocAndSet(pathBytes);
        const source = allocAndSet(entry.source);
        const ok = wasm.loomis_editor_preload_script(
          name.pointer, nameBytes.length,
          path.pointer, pathBytes.length,
          source.pointer, entry.source.length,
        );
        wasm.loomis_free(name.pointer, name.size);
        wasm.loomis_free(path.pointer, path.size);
        wasm.loomis_free(source.pointer, source.size);
        if (!ok) throw new Error(`could not preload script ${entry.name}`);
      }
      for (const entry of textureEntries) {
        const nameBytes = encoder.encode(entry.name);
        const pathBytes = encoder.encode(entry.path);
        const name = allocAndSet(nameBytes);
        const path = allocAndSet(pathBytes);
        const bytes = allocAndSet(entry.bytes);
        const ok = wasm.loomis_editor_preload_texture(
          name.pointer, nameBytes.length,
          path.pointer, pathBytes.length,
          bytes.pointer, entry.bytes.length,
        );
        wasm.loomis_free(name.pointer, name.size);
        wasm.loomis_free(path.pointer, path.size);
        wasm.loomis_free(bytes.pointer, bytes.size);
        if (!ok) throw new Error(`could not preload texture ${entry.name}`);
      }
      for (const entry of modelEntries) {
        const nameBytes = encoder.encode(entry.name);
        const pathBytes = encoder.encode(entry.path);
        const name = allocAndSet(nameBytes);
        const path = allocAndSet(pathBytes);
        const bytes = allocAndSet(entry.bytes);
        const ok = wasm.loomis_editor_preload_model(
          name.pointer, nameBytes.length,
          path.pointer, pathBytes.length,
          bytes.pointer, entry.bytes.length,
        );
        wasm.loomis_free(name.pointer, name.size);
        wasm.loomis_free(path.pointer, path.size);
        wasm.loomis_free(bytes.pointer, bytes.size);
        if (!ok) throw new Error(`could not preload model definition ${entry.name}`);
      }
      for (const entry of meshEntries) {
        const nameBytes = encoder.encode(entry.name);
        const pathBytes = encoder.encode(entry.path);
        const name = allocAndSet(nameBytes);
        const path = allocAndSet(pathBytes);
        const bytes = allocAndSet(entry.bytes);
        const ok = wasm.loomis_editor_preload_mesh(
          name.pointer, nameBytes.length,
          path.pointer, pathBytes.length,
          bytes.pointer, entry.bytes.length,
          entry.scale, entry.fit || 0,
        );
        wasm.loomis_free(name.pointer, name.size);
        wasm.loomis_free(path.pointer, path.size);
        wasm.loomis_free(bytes.pointer, bytes.size);
        if (!ok) throw new Error(`could not preload mesh ${entry.name}`);
      }
      for (const entry of tileEntries) {
        const nameBytes = encoder.encode(entry.name);
        const pathBytes = encoder.encode(entry.path);
        const name = allocAndSet(nameBytes);
        const path = allocAndSet(pathBytes);
        const bytes = allocAndSet(entry.bytes);
        const ok = wasm.loomis_editor_preload_tile(
          name.pointer, nameBytes.length,
          path.pointer, pathBytes.length,
          bytes.pointer, entry.bytes.length,
        );
        wasm.loomis_free(name.pointer, name.size);
        wasm.loomis_free(path.pointer, path.size);
        wasm.loomis_free(bytes.pointer, bytes.size);
        if (!ok) throw new Error(`could not preload tile ${entry.name}`);
      }
      wasm.loomis_editor_set_dp_ratio(dpr);
      const font = allocAndSet(fontBytes);
      let ok = 0;
      try {
        ok = wasm.loomis_editor_init(width, height, font.pointer, fontBytes.length);
      } finally {
        wasm.loomis_free(font.pointer, font.size);
      }
      if (!ok) {
        const message = readEngineString(
          wasm.loomis_editor_error_pointer(),
          wasm.loomis_editor_error_length(),
        );
        throw new Error(`editor init failed: ${message || "unknown error"}`);
      }

      ready = true;
      const coarse = window.matchMedia && window.matchMedia("(pointer: coarse)").matches;
      wasm.loomis_editor_set_coarse_pointer(coarse ? 1 : 0);
      watchDpr();
      canvas.focus();
      startProjectWatchers();
      void (async () => {
        const hadStoredFolder = await tryReconnectStoredFolder();
        if (!hadStoredFolder) await tryLoadFallbackProject();
      })();
      requestFrame();
    } catch (error) {
      fatal(error instanceof Error ? error.stack || error.message : String(error));
    }
  }

  function readEngineStringAt(pointer, length) {
    if (!pointer || !length) return "";
    return decoder.decode(new Uint8Array(memory.buffer, pointer, length));
  }

  window.__loomisEditor = {
    get frames() {
      return frames;
    },
    resetFrameStats() {
      frameTimeSamples = [];
      frameTimeTotalMs = 0;
      frameTimeCount = 0;
      return true;
    },
    get supportsDirectoryPicker() {
      return "showDirectoryPicker" in window && Boolean(window.isSecureContext);
    },
    connectDirectoryHandle(handle) {
      return connectProjectDirectory(handle);
    },
    rect(id) {
      if (!ready || !rml) return null;
      const encoded = encoder.encode(id);
      const idPointer = rml._malloc(Math.max(encoded.length, 1));
      const outPointer = rml._malloc(16);
      if (!idPointer || !outPointer) {
        if (idPointer) rml._free(idPointer);
        if (outPointer) rml._free(outPointer);
        return null;
      }
      try {
        if (encoded.length > 0) rml.HEAPU8.set(encoded, idPointer);
        const ok = rml._loomis_ui_element_rect(
          idPointer, encoded.length,
          outPointer, outPointer + 4, outPointer + 8, outPointer + 12,
        );
        if (!ok) return null;
        const values = new Int32Array(rml.HEAP32.buffer, outPointer, 4);
        return {
          x: values[0],
          y: values[1],
          width: values[2],
          height: values[3],
          cx: values[0] + values[2] / 2,
          cy: values[1] + values[3] / 2,
        };
      } finally {
        rml._free(idPointer);
        rml._free(outPointer);
      }
    },
    scrollIntoView(id) {
      if (!ready || !rml) return false;
      const encoded = encoder.encode(id);
      const idPointer = rml._malloc(Math.max(encoded.length, 1));
      if (!idPointer) return false;
      try {
        if (encoded.length > 0) rml.HEAPU8.set(encoded, idPointer);
        return rml._loomis_ui_scroll_element_into_view(idPointer, encoded.length) ? true : false;
      } finally {
        rml._free(idPointer);
      }
    },
    state() {
      if (!ready) return null;
      const name = readEngineStringAt(
        wasm.loomis_editor_debug_selected_name_pointer(),
        wasm.loomis_editor_debug_selected_name_length(),
      );
      const statusText = readEngineStringAt(
        wasm.loomis_editor_debug_status_pointer(),
        wasm.loomis_editor_debug_status_length(),
      );
      const profilerText = readEngineStringAt(
        wasm.loomis_editor_debug_profiler_pointer(),
        wasm.loomis_editor_debug_profiler_length(),
      );
      const scriptCount = wasm.loomis_editor_debug_script_count();
      const scriptInfos = [];
      for (let index = 0; index < scriptCount; index += 1) {
        const diagnostic = readEngineStringAt(
          wasm.loomis_editor_debug_script_diagnostic_pointer(index),
          wasm.loomis_editor_debug_script_diagnostic_length(index),
        );
        scriptInfos.push({
          ok: wasm.loomis_editor_debug_script_ok(index) !== 0,
          diagnostic,
        });
      }
      return {
        nodes: wasm.loomis_editor_debug_node_count(),
        selected: wasm.loomis_editor_debug_selected_index(),
        name,
        gizmo: wasm.loomis_editor_debug_gizmo(),
        playing: wasm.loomis_editor_debug_playing() !== 0,
        paused: wasm.loomis_editor_debug_play_paused() !== 0,
        timeScale: wasm.loomis_editor_debug_play_time_scale(),
        simElapsed: wasm.loomis_editor_debug_play_sim_elapsed(),
        playRunning: wasm.loomis_editor_debug_play_running() !== 0,
        dirty: wasm.loomis_editor_debug_dirty() !== 0,
        mobile: wasm.loomis_editor_debug_mobile() !== 0,
        drawer: wasm.loomis_editor_debug_drawer_open() !== 0,
        selectedX: wasm.loomis_editor_debug_selected_x(),
        canUndo: wasm.loomis_editor_debug_can_undo() !== 0,
        meshesDrawn: wasm.loomis_editor_debug_meshes_drawn(),
        status: statusText,
        profiler: profilerText,
        scenes: wasm.loomis_editor_debug_scene_count(),
        activeScene: wasm.loomis_editor_debug_active_scene(),
        scripts: scriptCount,
        selectedScript: wasm.loomis_editor_debug_selected_script(),
        scriptInfos,
        scriptInstances: wasm.loomis_editor_debug_script_instances(),
        cameraEyeX: wasm.loomis_editor_debug_camera_eye_x(),
        cameraTargetX: wasm.loomis_editor_debug_camera_target_x(),
        camera2dCenterX: wasm.loomis_editor_debug_camera_2d_center_x(),
        camera2dCenterY: wasm.loomis_editor_debug_camera_2d_center_y(),
        camera2dHalfHeight: wasm.loomis_editor_debug_camera_2d_half_height(),
        gizmoAxis: wasm.loomis_editor_debug_gizmo_axis(),
        selectedScaleX: wasm.loomis_editor_debug_selected_scale_x(),
        selectedYaw: wasm.loomis_editor_debug_selected_yaw(),
        selectedModelWidth: wasm.loomis_editor_debug_selected_model_width(),
        selectedModelOverrides: wasm.loomis_editor_debug_selected_model_override_count(),
        selectedModelRemoved: wasm.loomis_editor_debug_selected_model_removed() !== 0,
        terrainChunks: wasm.loomis_editor_debug_terrain_chunks_drawn(),
        terrainResident: wasm.loomis_editor_debug_terrain_chunks_resident(),
        terrainTriangles: wasm.loomis_editor_debug_terrain_triangles(),
        terrainLods: [
          wasm.loomis_editor_debug_terrain_lod(0),
          wasm.loomis_editor_debug_terrain_lod(1),
          wasm.loomis_editor_debug_terrain_lod(2),
        ],
        terrainResidentLods: [
          wasm.loomis_editor_debug_terrain_resident_lod(0),
          wasm.loomis_editor_debug_terrain_resident_lod(1),
          wasm.loomis_editor_debug_terrain_resident_lod(2),
        ],
        terrainBuilds: wasm.loomis_editor_debug_terrain_mesh_builds(),
        terrainBusy: wasm.loomis_editor_debug_terrain_busy() !== 0,
        sdfChunks: wasm.loomis_editor_debug_sdf_chunks_drawn(),
        sdfResident: wasm.loomis_editor_debug_sdf_chunks_resident(),
        sdfTriangles: wasm.loomis_editor_debug_sdf_triangles(),
        sdfResidentLods: [
          wasm.loomis_editor_debug_sdf_resident_lod(0),
          wasm.loomis_editor_debug_sdf_resident_lod(1),
          wasm.loomis_editor_debug_sdf_resident_lod(2),
        ],
        sdfBuilds: wasm.loomis_editor_debug_sdf_mesh_builds(),
        sdfBusy: wasm.loomis_editor_debug_sdf_busy() !== 0,
        voxelChunks: wasm.loomis_editor_debug_voxel_chunks_drawn(),
        voxelResident: wasm.loomis_editor_debug_voxel_chunks_resident(),
        voxelTriangles: wasm.loomis_editor_debug_voxel_triangles(),
        voxelResidentLods: [
          wasm.loomis_editor_debug_voxel_resident_lod(0),
          wasm.loomis_editor_debug_voxel_resident_lod(1),
          wasm.loomis_editor_debug_voxel_resident_lod(2),
        ],
        voxelBuilds: wasm.loomis_editor_debug_voxel_mesh_builds(),
        voxelBusy: wasm.loomis_editor_debug_voxel_busy() !== 0,
        textInputActive: wasm.loomis_editor_debug_text_input_active() !== 0,
        frameAvgMs: frameStats().avgMs,
        frameP95Ms: frameStats().p95Ms,
        frameMaxMs: frameStats().maxMs,
        frameSamples: frameStats().samples,
        frameTimeTotalMs,
        frameTimeCount,
        dpr: currentDpr(),
        folder: projectDirectoryName,
      };
    },
    textInputActive() {
      if (!ready || !rml) return false;
      return rml._loomis_ui_text_input_active() !== 0;
    },
    textInputValue() {
      if (!ready || !rml) return "";
      const capacity = 1024;
      const pointer = rml._malloc(capacity);
      if (!pointer) return "";
      try {
        const length = rml._loomis_ui_text_input_value_copy(pointer, capacity);
        if (!length) return "";
        const bytesCopy = new Uint8Array(rml.HEAPU8.slice(pointer, pointer + length));
        return new TextDecoder().decode(bytesCopy);
      } finally {
        rml._free(pointer);
      }
    },
    addNodes(count) {
      if (!ready || !wasm) return 0;
      const added = wasm.loomis_editor_debug_add_nodes(count);
      requestFrame();
      return added;
    },
    modelParam(index) {
      if (!ready || !wasm) return 0;
      return wasm.loomis_editor_debug_selected_model_param(index);
    },
    childCount(id) {
      if (!ready || !rml) return 0;
      const encoded = encoder.encode(id);
      const pointer = rml._malloc(Math.max(encoded.length, 1));
      if (!pointer) return 0;
      try {
        if (encoded.length > 0) rml.HEAPU8.set(encoded, pointer);
        return rml._loomis_ui_element_child_count(pointer, encoded.length);
      } finally {
        rml._free(pointer);
      }
    },
    importProjectFiles(entries) {
      const map = new Map();
      for (const [path, data] of Object.entries(entries || {})) {
        if (typeof data === "string") map.set(path, encoder.encode(data));
        else if (data instanceof Uint8Array) map.set(path, data);
        else map.set(path, new Uint8Array(data));
      }
      return importProjectFileMap(map).catch((error) => {
        console.error("[loomis] import project files failed", error);
        return false;
      });
    },
    openFallbackProject() {
      return tryLoadFallbackProject();
    },
    gizmoArm(axis) {
      if (!ready) return null;
      const pointer = wasm.loomis_alloc(16);
      if (!pointer) return null;
      try {
        if (!wasm.loomis_editor_debug_gizmo_arm(axis, pointer)) return null;
        return Array.from(new Float32Array(memory.buffer, pointer, 4));
      } finally {
        wasm.loomis_free(pointer, 16);
      }
    },
    gizmoRing(axis) {
      if (!ready) return null;
      const pointer = wasm.loomis_alloc(16);
      if (!pointer) return null;
      try {
        if (!wasm.loomis_editor_debug_gizmo_ring(axis, pointer)) return null;
        return Array.from(new Float32Array(memory.buffer, pointer, 4));
      } finally {
        wasm.loomis_free(pointer, 16);
      }
    },
    playEntityY(name) {
      if (!ready) return null;
      const bytes = encoder.encode(name);
      const pointer = wasm.loomis_alloc(Math.max(bytes.length, 1));
      if (!pointer) return null;
      new Uint8Array(memory.buffer, pointer, bytes.length).set(bytes);
      const value = wasm.loomis_editor_debug_play_entity_y(pointer, bytes.length);
      wasm.loomis_free(pointer, Math.max(bytes.length, 1));
      return value;
    },
  };

  start();
})();
