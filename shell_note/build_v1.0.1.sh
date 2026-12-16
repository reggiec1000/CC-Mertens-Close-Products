#!/bin/sh
# Builds Shell_Conjecture_Status_Note_v1.0.1.tex and .pdf from the Markdown source (pandoc 3, pdflatex).
set -e
N=Shell_Conjecture_Status_Note_v1.0.1
pandoc $N.md -o $N.tex -s --columns=1000 -V geometry:margin=1in -V fontsize=11pt \
  -V colorlinks=true -V linkcolor=black -V urlcolor=black -H header_v1.0.1.tex
sed -i 's/^\\textbf{Table 1\.}/\\Needspace*{22\\baselineskip}\n\\textbf{Table 1.}/; s/^\\textbf{Table 2\.}/\\Needspace*{14\\baselineskip}\n\\textbf{Table 2.}/' $N.tex
T=$(mktemp -d); cp $N.tex shell_spiral_v01.pdf "$T"/; ( cd "$T" && latexmk -pdf -interaction=nonstopmode -halt-on-error $N.tex >build.log 2>&1 ) || { tail -20 "$T"/build.log; exit 1; }
cp "$T"/$N.pdf . ; echo "overfull: $(grep -c Overfull "$T"/$N.log || true)"; grep "Output written" "$T"/$N.log
