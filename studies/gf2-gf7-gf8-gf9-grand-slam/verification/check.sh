#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
v=verify_grand_slam_duals.py
python3 -I -B "$v" >"$scratch/plain" & a=$!
python3 -I -O -B "$v" >"$scratch/optimized" & b=$!
python3 -I -B -W error "$v" >"$scratch/warnings" & c=$!
for file in audit/small.py audit/split.py audit/split_examples.py audit/fibers.py audit/baer.py witnesses/plane_audit.py witnesses/build.py prior_art/compare.py prior_art/literature.py; do
    python3 -I -B -W error "$file"
done > "$scratch/audit"
wait "$a"
wait "$b"
wait "$c"
for mode in plain optimized warnings; do
    cmp "$scratch/$mode" verification/r4.txt
done
tail -n 2 "$scratch/plain"
cmp "$scratch/audit" verification/audit.txt
python3 -I -B -W error audit/headlines.py
echo 'PASS R4 3/3 and auxiliary audits'
sha256sum -c SHA256SUMS
