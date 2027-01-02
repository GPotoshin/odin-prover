set -eu
P=$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies
T=tmp/pdfs
F=two-questions-about-lines
pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$T" "output/pdf/$F.tex" > "$T/compile.txt" || { tail -18 "$T/compile.txt"; exit 1; }
grep -E 'Warning|Overfull|Underfull|Output written' "$T/compile.txt" || true
"$P/native/poppler/bin/pdftoppm" -scale-to 930 -png "$T/$F.pdf" "$T/page"
