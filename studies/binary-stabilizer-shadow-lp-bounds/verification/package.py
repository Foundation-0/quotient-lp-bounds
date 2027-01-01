"""Build a normalized archive from a checked staging manifest, excluding run logs."""

import hashlib
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
manifest = (root / "SHA256SUMS").read_bytes()
payload = {"SHA256SUMS": manifest}
for line in manifest.decode().splitlines():
    digest, path = line.split("  ", 1)
    p = root / path
    if p.resolve().relative_to(root).as_posix() != path or p.is_symlink():
        raise ValueError("noncanonical path")
    data = p.read_bytes()
    if path in payload or hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("duplicate path or stale checksum")
    payload[path] = data
dest = root / "shadow-lp-bounds.zip"
with ZipFile(dest, "w") as out:
    for path, data in sorted(payload.items()):
        item = ZipInfo("shadow-lp-bounds/" + path, (2026, 12, 29, 0, 0, 0))
        item.create_system = 3
        item.external_attr = (0o100755 if path.endswith(".sh") else 0o100644) << 16
        out.writestr(item, data, compress_type=ZIP_DEFLATED, compresslevel=9)
print(len(payload), "members", hashlib.sha256(dest.read_bytes()).hexdigest(), dest.name)
