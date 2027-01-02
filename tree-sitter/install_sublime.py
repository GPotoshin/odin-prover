"""Builds the package for Sublime Text and puts it into place: python3 install_sublime.py <folder of fork-tree-sitter-odin>"""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
BUILD = HERE / "build"
LIBRARY = "tree-sitter-0.25.10"
PACKAGES = {"darwin": Path.home() / "Library/Application Support/Sublime Text/Packages", "linux": Path.home() / ".config/sublime-text/Packages"}


def build(fork):
    crate = BUILD / f"{LIBRARY}.crate"
    if not crate.exists():
        raise SystemExit("The library of tree-sitter is missing. Get it with\n"
                         f"curl -L --create-dirs -o '{crate}' https://crates.io/api/v1/crates/tree-sitter/0.25.10/download")
    with tarfile.open(crate) as source:
        source.extractall(BUILD, filter="data") if hasattr(tarfile, "data_filter") else source.extractall(BUILD)
    library = BUILD / LIBRARY
    sources = {"runtime.o": (library / "src/lib.c", library / "include", library / "src")}
    for name, grammar in (("oneprover", HERE), ("odin", fork)):
        for part in ("parser", "scanner"):
            sources[f"{name}_{part}.o"] = (grammar / f"src/{part}.c", grammar / "src")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda o: subprocess.run(["cc", "-O2", "-fPIC", "-std=c11", *(f"-I{folder}" for folder in sources[o][1:]), "-c", sources[o][0], "-o", BUILD / o],
                                               check=True), sources))
    (BUILD / "languages.a").unlink(missing_ok=True)
    subprocess.run(["ar", "rcs", BUILD / "languages.a", *(BUILD / o for o in sources)], check=True)
    result = BUILD / ("highlight.dylib" if sys.platform == "darwin" else "highlight.so")
    subprocess.run(["odin", "build", HERE / "sublime", "-build-mode:shared", "-o:speed", "-vet", f"-out:{result}"], check=True)
    return result


def install(fork):
    library = build(fork)
    package = PACKAGES[sys.platform] / "1prover"
    shutil.copytree(HERE / "sublime/package", package, dirs_exist_ok=True)
    (package / "queries").mkdir(exist_ok=True)
    shutil.copy(HERE / "queries/highlights.scm", package / "queries/oneprover.scm")
    (package / "queries/odin.scm").write_text((fork / "queries/highlights.scm").read_text() + "\n(verif_clauses) @injection.content\n")
    shutil.copy(library, package / "new")
    os.replace(package / "new", package / library.name)  # a running Sublime keeps the old one until it is started again


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    install(Path(sys.argv[1]).expanduser().resolve())
