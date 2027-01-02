# tree-sitter for 1prover

Colors, folding and indenting for `.1prover` files and for what stands behind `@Verif` in the comments of an Odin file. The grammar is called `oneprover`, because a name can't begin with a digit.

It follows [clause_parser.odin](../clause_parser.odin). On 2 January 2027 all 8,674 different expressions in this repository had the same tree here and in `-trace:ast`, apart from what 1prover rewrites, like the range of a `forall`.

## Comments in Odin

The Odin grammar has to know which comments are for 1prover. [fork-tree-sitter-odin](https://github.com/GPotoshin/fork-tree-sitter-odin) makes a `verif_comment` of them, with `verif_clauses` inside, and there this grammar is injected. Any other Odin grammar shows them as comments, as before.

## Neovim

```bash
(cd tree-sitter && tree-sitter build -o ~/.config/nvim/parser/oneprover.so)
```

```bash
mkdir -p ~/.config/nvim/queries && ln -s "$PWD/tree-sitter/queries" ~/.config/nvim/queries/oneprover
```

In the configuration:

```lua
vim.filetype.add({ extension = { ["1prover"] = "1prover" } })
vim.treesitter.language.register("oneprover", "1prover")
vim.api.nvim_create_autocmd("FileType", { pattern = "1prover", callback = function() vim.treesitter.start() end })
```

For the comments in Odin files the parser of the fork goes to `~/.config/nvim/parser/odin.so`. If the other queries come from nvim-treesitter, this is added in `~/.config/nvim/after/queries/odin/injections.scm`:

```scheme
;; extends
((verif_clauses) @injection.content
  (#set! injection.language "oneprover"))
```

and this in `highlights.scm` beside it:

```scheme
;; extends
(verif_comment) @comment
```

Then a clause in a comment has the same colors as the code. For paler ones, halfway to the color of a comment, [pale.lua](pale.lua) goes to `~/.config/nvim/plugin/oneprover.lua`, a file `~/.config/nvim/queries/oneprover_comment/highlights.scm` with the line `; inherits: oneprover` is made, and the injection above says `"oneprover_comment"`.

## Zed

It needs a clang that can build WebAssembly (`clang --print-targets`), and the Odin extension:

```bash
python3 tree-sitter/install_zed.py ~/work/fork-tree-sitter-odin
```

This makes an extension for `.1prover` files. The Odin extension is replaced by a copy with the parser of the fork. Both are in `~/Library/Application Support/Zed/extensions/dev`, and Zed doesn't update them. After that Zed is restarted, or the Odin language server stays off. To get the old Odin extension back, uninstall it in Zed and install it again.

Clauses in comments have the color names `keyword.pale`, `function.pale` and so on. A theme that doesn't have them shows the colors of the code. They can be set in the settings:

```json
"theme_overrides": { "Gruvbox Dark Hard": { "syntax": { "keyword.pale": { "color": "#c57d68" } } } }
```

## Sublime Text

Sublime has no tree-sitter, so the package brings it along:

```bash
python3 tree-sitter/install_sublime.py ~/work/fork-tree-sitter-odin
```

It needs Odin and a C compiler, and the source of tree-sitter's library. If that is missing, the script says how to get it. The package colors `.1prover` and `.odin` files, and goes to `Packages/1prover`. It is tested with build 4215 on a Mac with an M1.

- [highlight.odin](sublime/highlight.odin) parses, and says which color name every character has. After a change only what is different is parsed again.
- [oneprover.py](sublime/package/oneprover.py) makes regions of that. A region has the text color of its scope if the color scheme gives the scope a background, so the plugin adds such rules to every color scheme that is used, in `Packages/1prover/colors`. `OWN_PART` says how pale the clauses in comments are.

After installing it again, Sublime is restarted.

## Changing it

Whoever changes what a clause can say changes [grammar.js](grammar.js) too:

```bash
(cd tree-sitter && tree-sitter generate && python3 check.py)
```

The editors have copies, so after that the parsers are installed again.

`check.py` runs the tests in `test/corpus`, and parses every `.1prover` file and every clause in a comment of this repository. `src/scanner.c` has the one thing that `grammar.js` can't say: in a proof, an `if` on a new line is a step, and on the same line it is `x if c else y`.
