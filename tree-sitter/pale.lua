-- The clauses of 1prover in the comments of Odin. They are a language of their own, so that they can have colors of their own:
-- the ones of a .1prover file, but paler, halfway to the color of a comment.
local parser = vim.api.nvim_get_runtime_file("parser/oneprover.so", false)[1]
if not parser then return end
vim.treesitter.language.add("oneprover_comment", { path = parser, symbol_name = "oneprover" })

local function style(capture)
  while capture do
    local found = vim.api.nvim_get_hl(0, { name = "@" .. capture, link = false })
    if found.fg then return found end
    capture = capture:match("(.*)%.")
  end
  return vim.api.nvim_get_hl(0, { name = "Normal", link = false })
end

local function halfway(a, b)
  local color = 0
  for _, shift in ipairs({ 16, 8, 0 }) do
    color = color * 256 + math.floor((bit.band(bit.rshift(a, shift), 255) + bit.band(bit.rshift(b, shift), 255)) / 2 + 0.5)
  end
  return color
end

local function set_colors()
  local comment = style("comment").fg
  for _, capture in ipairs(vim.treesitter.query.get("oneprover", "highlights").captures) do
    local new = style(capture)
    if capture ~= "spell" and comment and new.fg then
      new.fg = halfway(new.fg, comment)
      vim.api.nvim_set_hl(0, "@" .. capture .. ".oneprover_comment", new)
    end
  end
end

set_colors()
vim.api.nvim_create_autocmd("ColorScheme", { callback = set_colors })
