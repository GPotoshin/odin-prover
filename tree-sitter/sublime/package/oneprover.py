"""Colors .1prover and Odin files with tree-sitter.

The work is done by highlight.odin. Here its colors only become regions of Sublime, which is the one way for a plugin to color text:
a region has the text color of its scope, if the color scheme gives this scope a background too. So for every color scheme that is used
a few rules are added, in the folder colors. Clauses in the comments of Odin get paler ones, closer to the color of a comment.
"""

import ctypes
import json
from pathlib import Path

import sublime
import sublime_plugin

HERE = Path(__file__).resolve().parent
OWN_PART = 0.5  # of the color of a clause in a comment, the rest is the color of the comment

# The names in the queries, and what Sublime calls that. Without an entry "a.b" is looked up as "a".
SCOPES = {
    "attribute": "variable.annotation", "boolean": "constant.language", "character": "string.quoted.single", "comment": "comment.block",
    "conditional": "keyword.control", "constant": "constant.other", "constant.builtin": "constant.language", "field": "variable.other.member",
    "float": "constant.numeric", "function": "entity.name.function", "function.builtin": "support.function", "function.call": "variable.function",
    "function.macro": "support.function", "include": "keyword.control.import", "keyword": "keyword.control", "keyword.function": "storage.type",
    "keyword.operator": "keyword.operator.word", "keyword.type": "storage.type", "label": "entity.name.label", "module": "entity.name.namespace",
    "namespace": "entity.name.namespace", "number": "constant.numeric", "operator": "keyword.operator", "parameter": "variable.parameter",
    "preproc": "variable.annotation", "punctuation": "punctuation.separator", "punctuation.bracket": "punctuation.section",
    "repeat": "keyword.control", "storageclass": "storage.modifier", "string": "string.quoted.double", "string.escape": "constant.character.escape",
    "type": "support.type", "variable": "variable.other", "variable.builtin": "variable.language", "variable.member": "variable.other.member",
    "variable.parameter": "variable.parameter",
}


class Span(ctypes.Structure):
    _fields_ = [("color", ctypes.c_uint32), ("start", ctypes.c_uint32), ("end", ctypes.c_uint32)]


def load():
    library = ctypes.CDLL(str(HERE / ("highlight.dylib" if sublime.platform() == "osx" else "highlight.so")))
    pointer, number = ctypes.c_void_p, ctypes.c_uint32
    for name, result, *arguments in (
        ("highlighter_new", pointer, ctypes.c_bool, ctypes.c_char_p, number, pointer, ctypes.POINTER(number)),
        ("highlighter_name", pointer, pointer, number, ctypes.POINTER(number)),
        ("document_new", pointer, pointer),
        ("document_delete", None, pointer),
        ("document_update", ctypes.c_ssize_t, pointer, ctypes.c_char_p, ctypes.c_ssize_t, ctypes.POINTER(ctypes.POINTER(Span))),
    ):
        function = getattr(library, name)
        function.restype, function.argtypes = result, arguments
    return library


def scope_of(name):
    while name and name not in SCOPES:
        name = name.rpartition(".")[0]
    return SCOPES.get(name, "")


def region_scope(kind, scope):
    return f"oneprover.{kind}.{scope.replace('.', '-')}" if scope else ""


class Highlighter:
    """A language, and the scope for each of its colors"""

    def __init__(self, language, clauses=None):
        query = (HERE / "queries" / f"{language}.scm").read_bytes()
        error_at = ctypes.c_uint32()
        self.pointer = LIBRARY.highlighter_new(language == "odin", query, len(query), clauses and clauses.pointer, error_at)
        if not self.pointer:
            raise ValueError(f"queries/{language}.scm doesn't fit its grammar: {query[error_at.value:][:60]}")
        names, length = [], ctypes.c_uint32()
        while name := LIBRARY.highlighter_name(self.pointer, len(names), length):
            names.append(ctypes.string_at(name, length.value).decode())
        own = len(names) - (len(clauses.scopes) if clauses else 0)
        self.scopes = [region_scope("code" if i < own else "clause", scope_of(name)) for i, name in enumerate(names)]


LIBRARY = load()
CLAUSES = Highlighter("oneprover")
HIGHLIGHTERS = {"source.1prover": CLAUSES, "source.odin": Highlighter("odin", CLAUSES)}


def scope_of_syntax(settings):
    syntax = sublime.syntax_from_path(settings.get("syntax") or "")
    return syntax.scope if syntax else ""


class TreeSitterColors(sublime_plugin.ViewEventListener):
    @classmethod
    def is_applicable(cls, settings):
        return scope_of_syntax(settings) in HIGHLIGHTERS

    def __init__(self, view):
        super().__init__(view)
        self.highlighter = HIGHLIGHTERS[scope_of_syntax(view.settings())]
        self.document = LIBRARY.document_new(self.highlighter.pointer)
        self.seen = -1
        self.shown = set()
        sublime.set_timeout_async(self.update)

    def __del__(self):
        for scope in self.shown:
            self.view.erase_regions(scope)
        LIBRARY.document_delete(self.document)

    def on_modified_async(self):
        self.update()

    on_reload_async = on_revert_async = on_modified_async

    def on_activated_async(self):
        add_colors(self.view)

    def update(self):
        if self.view.change_count() == self.seen:
            return  # several changes came together, and all of them were in the text of the first call
        self.seen = self.view.change_count()
        text = self.view.substr(sublime.Region(0, self.view.size())).encode("utf-32-le", "surrogatepass")
        spans, regions = ctypes.POINTER(Span)(), {}
        count = LIBRARY.document_update(self.document, text, len(text) // 4, spans)
        for span in spans[:count]:
            regions.setdefault(self.highlighter.scopes[span.color], []).append(sublime.Region(span.start, span.end))
        regions.pop("", None)
        for scope in self.shown - regions.keys():
            self.view.erase_regions(scope)
        for scope, places in regions.items():
            self.view.add_regions(scope, places, scope, flags=sublime.DRAW_NO_OUTLINE | sublime.NO_UNDO)
        self.shown = set(regions)
        add_colors(self.view)


def add_colors(view):
    """Rules for the color scheme of this view. Sublime adds up all files that have the name of a color scheme."""
    path = view.settings().get("color_scheme")
    if path == "auto":
        path = sublime.ui_info()["color_scheme"]["resolved_value"]
    if path in add_colors.done:
        return
    add_colors.done.add(path)
    comment = view.style_for_scope(SCOPES["comment"])["foreground"]
    rules = []
    for scope in sorted(set(SCOPES.values())):
        style = view.style_for_scope(scope)
        fonts = " ".join(font for font in ("bold", "italic") if style.get(font))
        for kind, color in (("code", style["foreground"]), ("clause", mixed(style["foreground"], comment))):
            rules.append({"scope": region_scope(kind, scope), "foreground": color, "background": "#00000101", "font_style": fonts})
    file = HERE / "colors" / (Path(path).stem + ".sublime-color-scheme")
    text = json.dumps({"variables": {}, "globals": {}, "rules": rules}, indent="\t")
    if not file.exists() or file.read_text() != text:
        file.parent.mkdir(exist_ok=True)
        file.write_text(text)


add_colors.done = set()


def mixed(a, b):
    """Both are like #ff0000"""
    return "#" + "".join(f"{round(int(a[i:i + 2], 16) * OWN_PART + int(b[i:i + 2], 16) * (1 - OWN_PART)):02x}" for i in (1, 3, 5))
