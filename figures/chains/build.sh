#!/bin/sh
# Build the proof-chain diagrams: <name>.pdf, <name>.png (300 dpi), <name>.svg
cd "$(dirname "$0")" || exit 1
for f in far_fields near_fields sampling legend; do
  pdflatex -interaction=nonstopmode -halt-on-error "$f.tex" > /dev/null || { echo "error in $f.tex (see $f.log)"; exit 1; }
  pdftoppm -r 300 -png -singlefile "$f.pdf" "$f"
  pdftocairo -svg "$f.pdf" "$f.svg"
  rm -f "$f.aux" "$f.log"
done
echo "built: far_fields, near_fields, sampling, legend (.pdf .png .svg)"
