#!/bin/sh
# From the submission root. All comparisons are offline.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
v=verify_gfq_duals.py
python3 -I -B "$v" >"$work/normal"
python3 -I -O -B "$v" >"$work/optimized"
python3 -I -B -W error "$v" >"$work/warnings"
cmp "$work/normal" "$work/optimized"
cmp "$work/normal" "$work/warnings"
cmp "$work/normal" verification/r4.txt
cat "$work/normal"
for program in audit/exhaustive.py audit/split.py witnesses/build.py prior_art/compare.py prior_art/five/compare.py prior_art/five/citations.py prior_art/five/small_lines.py
do
    python3 -I -B -W error "$program"
done
python3 -I -B -W error verification/monotone_counts.py
sha256sum -c SHA256SUMS
