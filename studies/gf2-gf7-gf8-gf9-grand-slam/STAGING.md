# Staging for Foundation-0/quotient-lp-bounds

Place the files named in [SHA256SUMS](SHA256SUMS) and that manifest itself under `studies/gf2-gf7-gf8-gf9-grand-slam/`, preserving relative paths. The study is self-contained. The proposed entry point is [REPORT.md](REPORT.md). No upload or repository change is part of this package.

| Path | Contents |
|---|---|
| [Report](REPORT.md) | Scope, scorecards, proofs, geometry, exact matrices and limitations |
| [Verifier](verify_grand_slam_duals.py) | Standalone proof checks, witness validation and 27 rejection tests |
| [certificates](certificates/) | Reductions, equalities, coverage, ordered compressed JSON Lines proofs, alternative residue proofs and compact sweep bases |
| [data](data/) | Parsed Grassl tables, live length limits, UTC times and response hashes |
| [witnesses](witnesses/) | All 97 generators, construction inputs, reconstruction and plane proofs |
| [audit](audit/) | Derivations, small-code checks, printed-data checks and optional full LP audit |
| [prior_art](prior_art/FINDINGS.md) | Numerical comparison, receipts, queries, coverage and priority caveats |
| [search](search/README.md) | Optional replay, discovery, capture sources and environment pins |
| [verification](verification/) | Offline check script and expected transcripts |

## Review

From the study root run `sh verification/check.sh`. It runs the three isolated interpreter modes, checks the audit and the printed headline data, and runs `sha256sum -c SHA256SUMS`. Use Python 3.11 or newer, a POSIX shell, `mktemp`, `cmp` and `sha256sum`. The proof check needs no network, compiler, solver environment, external data or sibling studies.

For a fresh local copy, set `DEST` to the intended new study directory. The following command copies only the reviewed files, verifies their digests on the way in and refuses an existing destination.

```sh
python3 -I -B - "$DEST" <<'PY'
import hashlib, pathlib, shutil, sys
dst = pathlib.Path(sys.argv[1])
dst.mkdir(parents=True, exist_ok=False)
for line in pathlib.Path("SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    path = pathlib.Path(name)
    if path.is_absolute() or ".." in path.parts or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(name)
    (dst / path).parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(path, dst / path)
shutil.copy2("SHA256SUMS", dst)
PY
(cd "$DEST" && sh verification/check.sh)
```

Exclude local transcripts, caches, compiled programs, solver work files, archives and raw downloads. The compressed JSON Lines files are data streams read individually by the checker or the optional sweep reconstruction. Keep the comparison date and explicit N1 caveat in downstream summaries. This study claims only the binary extension and the three additional fields. The combined table uses the older studies' own scopes and labels.
