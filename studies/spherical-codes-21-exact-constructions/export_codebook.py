import argparse
import json
from fractions import Fraction

from verify_spherical_codes import blocks, build, check, rational, qmax

def export(d, n):
    supported = (
        (d == 22 and 75 <= n <= 79)
        or (d == 23 and 87 <= n <= 102)
    )
    if not supported:
        raise ValueError("unsupported codebook")

    raw, algebraic_cosine = build(d, n, blocks())
    check(d, n, raw, algebraic_cosine)

    points = [rational(d, x) for x in raw]
    cosine = qmax(d, n, points)

    return {
        "schema": "spherical_codes.spherical_code.v1",
        "dimension": d,
        "cardinality": n,
        "index_bits": (n - 1).bit_length(),
        "coordinate_encoding": "integer_vector_over_denominator",
        "maximum_cosine": str(cosine),
        "minimum_squared_distance": str(2 * (1 - cosine)),
        "decoding_radius_squared": str((1 - cosine) / 2),
        "points": [
            {
                "numerators": [str(z) for z in v],
                "denominator": str(r),
            }
            for v, r in points
        ],
    }

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("dimension", type=int)
    parser.add_argument("cardinality", type=int)
    args = parser.parse_args()
    result = export(args.dimension, args.cardinality)
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
