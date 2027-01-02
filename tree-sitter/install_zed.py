"""Builds the grammars for Zed and links them in: python3 install_zed.py [folder of fork-tree-sitter-odin]

With the folder, the installed Odin extension is copied, gets the grammar of the fork, and the copy takes its place.
"""

from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ZED = Path.home() / "Library/Application Support/Zed/extensions"
OURS = ZED / "dev"  # Zed looks only into "installed", and never updates what is a link there

# What the scanners need of the C library. Zed has strcmp, memcmp, iswspace and the like, but nothing of ctype.h.
HEADERS = {
    "string.h": "#pragma once\n#include <stddef.h>\nvoid *memcpy(void *, const void *, size_t); void *memset(void *, int, size_t);\n"
                "int memcmp(const void *, const void *, size_t); int strcmp(const char *, const char *); size_t strlen(const char *);\n",
    "stdlib.h": "#pragma once\n#include <stddef.h>\nvoid *malloc(size_t); void *calloc(size_t, size_t); void *realloc(void *, size_t); void free(void *);\n",
    "wctype.h": "#pragma once\ntypedef unsigned wint_t;\nint iswspace(wint_t); int iswalpha(wint_t); int iswalnum(wint_t); int iswdigit(wint_t);\n",
    "ctype.h": "#pragma once\nstatic inline int isdigit(int c) { return (unsigned)c - '0' < 10; }\n"
               "static inline int isalpha(int c) { return ((unsigned)c | 32) - 'a' < 26; }\n"
               "static inline int isalnum(int c) { return isalpha(c) || isdigit(c); }\n",
    "stdio.h": "#pragma once\n",
    "assert.h": "#pragma once\n#define assert(x) ((void)0)\n",
}

MANIFEST = """id = "1prover"
name = "1prover"
version = "0.1.0"
schema_version = 1
description = "Clauses of 1prover, in .1prover files and in the comments of Odin."
repository = "https://github.com/GPotoshin/odin-prover"
authors = ["George Potoshin"]
languages = ["languages/1prover", "languages/1prover-comment"]

[grammars.oneprover]
repository = "https://github.com/GPotoshin/odin-prover"
rev = "main"
path = "tree-sitter"
"""

CONFIG = """name = "1prover"
grammar = "oneprover"
path_suffixes = ["1prover"]
line_comments = ["// "]
block_comment = ["/* ", " */"]
autoclose_before = ";:.,=}])>"
hard_tabs = true
brackets = [
    { start = "{", end = "}", close = true, newline = true },
    { start = "[", end = "]", close = true, newline = true },
    { start = "(", end = ")", close = true, newline = true },
    { start = "\\"", end = "\\"", close = true, newline = false },
]
"""

# In a comment of Odin the clauses are another language, so that a theme can give them paler colors than the code has
COMMENT_CONFIG = 'name = "1prover-comment"\ngrammar = "oneprover"\nhidden = true\n'

BRACKETS = '("(" @open ")" @close)\n("[" @open "]" @close)\n("{" @open "}" @close)\n'
INDENTS = '(case) @indent\n(_ "{" @start "}" @end) @indent\n(_ "(" @start ")" @end) @indent\n(_ "[" @start "]" @end) @indent\n'
OUTLINE = "".join(f'({node} name: (identifier) @name "{word}" @context) @item\n' for node, word in (
    ("contract", "contract"), ("pred_definition", "pred"), ("func_definition", "func"), ("lemma_definition", "lemma"),
    ("axiom_definition", "axiom"))) + "(type_definition name: (identifier) @name) @item\n(constant_definition name: (identifier) @name) @item\n"

# The themes of Zed have other names for some colors than Neovim
COLORS = {"@variable.member": "@property", "@variable.builtin": "@variable.special", "@keyword.directive": "@preproc", "@module": "@namespace",
          "@character": "@string", "@comment @spell": "@comment"}
PALE = ["attribute", "boolean", "constant", "function.builtin", "function", "keyword", "label", "namespace", "number", "operator", "preproc",
        "property", "punctuation.bracket", "punctuation.delimiter", "string.special", "string", "type", "variable.special", "variable"]

ODIN = {
    "highlights.scm": "\n; The clauses of 1prover\n(verif_comment) @comment\n",
    "injections.scm": '\n; The clauses of 1prover\n((verif_clauses) @injection.content\n  (#set! injection.language "1prover-comment"))\n',
}


def build(grammar, name, out):
    """tree-sitter itself would want emscripten for that"""
    with tempfile.TemporaryDirectory() as headers:
        for file, text in HEADERS.items():
            (Path(headers) / file).write_text(text)
        linker = ["--experimental-pic", f"--export=tree_sitter_{name}", "--allow-undefined", "--no-entry", "--strip-debug"]
        subprocess.run(["clang", "--target=wasm32-unknown-unknown", "-Oz", "-fPIC", "-fvisibility=hidden", "-DNDEBUG", "-nostdlib", "-shared",
                        f"-I{headers}", f"-I{grammar}/src", *(f"-Wl,{x}" for x in linker), "-o", out,
                        f"{grammar}/src/parser.c", f"{grammar}/src/scanner.c"], check=True)


def link(name):
    place = ZED / "installed" / name
    if place.is_symlink():
        place.unlink()
    elif place.exists():
        shutil.rmtree(place)  # its copy is in OURS
    place.symlink_to(OURS / name)


def install_1prover():
    extension = OURS / "1prover"
    languages = extension / "languages"
    (extension / "grammars").mkdir(exist_ok=True)
    build(HERE, "oneprover", extension / "grammars/oneprover.wasm")
    colors = (HERE / "queries/highlights.scm").read_text()
    for old, new in COLORS.items():
        colors = re.sub(re.escape(old) + r"(?![\w.])", new, colors)
    pale = re.sub(r"@(" + "|".join(map(re.escape, PALE)) + r")\b[\w.]*", r"@\1.pale", colors)
    for name, files in {
        "1prover": {"config.toml": CONFIG, "highlights.scm": colors, "brackets.scm": BRACKETS, "indents.scm": INDENTS, "outline.scm": OUTLINE},
        "1prover-comment": {"config.toml": COMMENT_CONFIG, "highlights.scm": pale, "brackets.scm": BRACKETS},
    }.items():
        (languages / name).mkdir(parents=True, exist_ok=True)
        for file, text in files.items():
            (languages / name / file).write_text(text)
    (extension / "extension.toml").write_text(MANIFEST)
    link("1prover")


def install_odin(fork):
    extension, installed = OURS / "odin", ZED / "installed/odin"
    if not installed.exists():
        raise SystemExit("First install the Odin extension in Zed")
    if not installed.is_symlink():
        shutil.rmtree(extension, ignore_errors=True)
        shutil.copytree(installed, extension)
    build(fork, "odin", extension / "grammars/odin.wasm")
    for file, text in ODIN.items():
        query = extension / "languages/odin" / file
        query.write_text(query.read_text().split("\n; The clauses of 1prover\n")[0] + text)
    link("odin")


if __name__ == "__main__":
    install_1prover()
    if len(sys.argv) > 1:
        install_odin(Path(sys.argv[1]).expanduser().resolve())
