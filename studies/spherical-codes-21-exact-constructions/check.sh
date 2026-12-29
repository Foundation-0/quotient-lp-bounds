#!/usr/bin/env bash
set -euo pipefail

expected=9cde147e49a4fb600687770b083d668369befd4ebf8dfd8ef21c48b8e7a4dea5

verify_mode() {
    actual="$(
        python3 "$@" verify_spherical_codes.py |
        sha256sum |
        cut -d ' ' -f 1
    )"
    test "$actual" = "$expected"
    printf 'PASS %s %s\n' "$*" "$actual"
}

verify_mode -I -B
verify_mode -I -O -B
verify_mode -I -B -W error
