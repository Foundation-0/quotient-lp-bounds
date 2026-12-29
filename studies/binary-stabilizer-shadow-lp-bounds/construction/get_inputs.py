"""Optional producer replay only. Fetch the eight hash-pinned data sources."""
import csv
import hashlib
from pathlib import Path
import sys
import urllib.request

from build import HERE, INPUTS, OMAR


def main(directory):
    with (HERE.parent / "prior_art/receipts.csv").open() as f:
        urls = {row["sha256"]: row["url"] for row in csv.DictReader(f)}
    directory.mkdir(exist_ok=True, parents=True)
    inputs = {f"{key}.zip": digest for key, digest in INPUTS.items()}
    inputs.update(OMAR)
    for filename, digest in inputs.items():
        target = directory / filename
        if target.exists():
            data = target.read_bytes()
        else:
            with urllib.request.urlopen(urls[digest], timeout=90) as response:
                data = response.read(2000000)
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"unexpected input {filename}")
        if not target.exists():
            target.write_bytes(data)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
