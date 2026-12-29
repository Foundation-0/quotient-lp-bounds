#!/usr/bin/env bash
set -eu
export CUDA_VISIBLE_DEVICES=""
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
gcc -std=c11 -O3 -Wall -Wextra -Wpedantic search/upper_search.c -o "$tmp/upper"
while read -r -a params; do
   "$tmp/upper" "${params[@]}" 2>"$tmp/log" || { cat "$tmp/log" >&2; exit 1; }
done < search/upper_trials.txt > "$tmp/out"
mv "$tmp/out" certificates/upper/tabu.jsonl
