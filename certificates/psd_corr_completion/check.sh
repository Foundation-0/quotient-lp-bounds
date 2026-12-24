#!/usr/bin/env bash
# Run every check in this folder. After the build the independent checks run side by side.
set -euo pipefail
cd "$(dirname "$0")"
logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT

sha256sum --quiet -c SHA256SUMS
echo "ok: file hashes"
lake build > "$logs/build" 2>&1 || { cat "$logs/build"; exit 1; }
echo "ok: lake build"

oracle_modes() {
  python3 -I -B verify_psd_corr_completion.py > "$logs/a"
  python3 -I -O -B verify_psd_corr_completion.py > "$logs/b"
  python3 -I -B -W error verify_psd_corr_completion.py > "$logs/c"
  cmp "$logs/a" "$logs/b"
  cmp "$logs/a" "$logs/c"
  tail -n 1 "$logs/a"
  sha256sum < "$logs/a"
}

names=(audit kernel oracle faults)
pids=()
(lake env lean Audit.lean) > "$logs/audit" 2>&1 & pids+=($!)
(lake env leanchecker --fresh PsdCorrCompletion < /dev/null) > "$logs/kernel" 2>&1 & pids+=($!)
(set -e; oracle_modes) > "$logs/oracle" 2>&1 & pids+=($!)
(python3 -I -B test_planted_faults.py) > "$logs/faults" 2>&1 & pids+=($!)

status=0
for i in "${!names[@]}"; do
  if wait "${pids[$i]}"; then
    echo "ok: ${names[$i]}"
    tail -n 2 "$logs/${names[$i]}"
  else
    echo "FAILED: ${names[$i]}"
    cat "$logs/${names[$i]}"
    status=1
  fi
done
exit "$status"
