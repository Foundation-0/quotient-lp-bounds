"""Serialize polished seeds and LP hints. Run from this directory."""

from pathlib import Path
import json


def load(rows):
    return [json.loads(p.read_text()) for p in rows]


def order(row):
    return row["d"], row["t"]


def assemble():
    boxes = sorted(load(Path("tmp").glob("[45]_*.json")), key=order)
    lower = sorted(load(Path("tmp").glob("ok*.json")), key=order)
    out = {
        "boxes": boxes,
        "lower": lower,
        "shells": [{"name": "F4", "t": 7, "n": 48}, {"name": "H4", "t": 11, "n": 120}],
        "fifth_bound": 32,
    }
    if len(boxes) != 20 or len(lower) != 25:
        raise ValueError("incomplete discovery")
    Path("tmp/higher.json").write_text(json.dumps(out, sort_keys=True, indent=1) + "\n")


if __name__ == "__main__":
    assemble()
