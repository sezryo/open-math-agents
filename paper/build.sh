#!/usr/bin/env bash
# Build the PDF from exactly the files in the source archive.
set -euo pipefail
cd "$(dirname "$0")"
out=$PWD
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
base=Meng-Dyadic-Groups
archive="$base-arXiv.tar.gz"
# The default epoch is the date printed in the manuscript.
export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-1797379200}
export FORCE_SOURCE_DATE=1
export TZ=UTC LC_ALL=C

tar --format=ustar --owner=0 --group=0 --numeric-owner \
  --mode=0644 --mtime="@$SOURCE_DATE_EPOCH" -cf - \
  main.tex anc/README.txt anc/Estimates.lean anc/actions.g anc/actions.txt \
  anc/census.g anc/census.txt anc/verify.py | gzip -n -9 > "$temp/$archive"
mkdir "$temp/src"
cd "$temp/src"
tar -xzf "$temp/$archive"
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -file-line-error \
    -halt-on-error main.tex > "$temp/pass-$pass.log" || {
      tail -40 "$temp/pass-$pass.log"
      exit 1
    }
done
if grep -E 'undefined references|Citation .* undefined|Reference .* undefined|Overfull' main.log; then
  echo 'Inspect the LaTeX diagnostics.' >&2
  exit 1
fi
if command -v qpdf >/dev/null 2>&1; then
  qpdf --check main.pdf
fi
python3 -IB anc/verify.py | tee "$temp/proof.txt"
cmp "$out/../results/paper.txt" "$temp/proof.txt"
cp main.pdf "$out/$base.pdf"
cp "$temp/$archive" "$out/"
cd "$out"
sha256sum "$base.pdf" "$archive" > SHA256SUMS
cat SHA256SUMS
