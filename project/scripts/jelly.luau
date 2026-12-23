-- Demo play-mode script: gently bobs the Jelly Cube and animates its Shear3D.
-- Edit and save this file to see state-preserving hot reload while playing.

local M = {}
local base_x = -2.2
local base_y = 0.75
local base_z = 1.2
local captured = false

local function capture(entity)
  local x, y, z = loomis.get_position3d(entity)
  if y ~= nil then
    base_x, base_y, base_z = x, y, z
    captured = true
  end
end

function M.on_start(entity)
  capture(entity)
end

function M.update(entity, dt)
  if not captured then capture(entity) end
  if not captured then return end
  local t = loomis.time()
  local y = base_y + math.sin(t * 2.5) * 0.25
  loomis.set_position3d(entity, base_x, y, base_z)
  local shear = 0.16 * math.sin(t * 5.0)
  loomis.set_vector(entity, "render.Shear3D", "shear", { shear, 0, 0, 0, 0, 0 })
end

return M
