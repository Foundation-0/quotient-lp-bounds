#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python -I -B verify_quantum_codes.py > "$tmp/default.txt"
python -I -O -B verify_quantum_codes.py > "$tmp/optimized.txt"
python -I -B -W error verify_quantum_codes.py > "$tmp/warnings.txt"
cmp "$tmp/default.txt" "$tmp/optimized.txt"
cmp "$tmp/default.txt" "$tmp/warnings.txt"
cp "$tmp"/*.txt verification/
cat verification/default.txt
sha256sum verification/*.txt
