"""Targeted corruptions. Digest barriers are bypassed for mathematical tests."""

import json
import sys
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import independent_recheck as two
import verify_classical_terwilliger as one


def dump(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True).encode("ascii")


def guard(test, why):
    if not test:
        raise RuntimeError(why)


def run():
    raw = (ROOT / "manifest.json").read_bytes()
    directory = ROOT / "certificates"
    files = [f.name for f in directory.iterdir()]
    manifest = one.inventory(raw, files, one.PIN)
    index = {r["statement"]["id"]: r for r in manifest}
    results = []

    def test(name, kind, calls, reason=None):
        record = dict(id=name, kind=kind)
        for tag, call in calls.items():
            try:
                call()
            except ValueError as exc:
                if tag == "primary" and reason is not None:
                    guard(str(exc) == reason, f"{name} reached {exc} instead of {reason}")
                record[tag] = "rejected"
            else:
                record[tag] = "survived"
        results.append(record)

    def package(name, fn, reason):
        test(name, "inventory", {"primary": fn}, reason)

    package("lost file", lambda: one.inventory(raw, files[1:], one.PIN), "file inventory")
    package("extra file", lambda: one.inventory(raw, files + ["rogue.json"], one.PIN), "file inventory")
    package("manifest pin", lambda: one.inventory(raw, files, "0" * 64), "manifest digest")
    package(
        "duplicate record",
        lambda: one.inventory(dump(manifest + manifest[:1]), files, one.PIN),
        "file inventory",
    )
    altered = deepcopy(manifest)
    altered[0]["sha256"] = "a" * 64
    package(
        "substituted digest", lambda: one.inventory(dump(altered), files, one.PIN), "manifest digest"
    )
    package(
        "statement transplant",
        lambda: one.bind((directory / files[0]).read_bytes(), index[files[1][:-5]]),
        "certificate digest",
    )
    for token in (
        b"-0",
        b"-0\n",
        b"1e0",
        b"1.0",
        b"1E-9",
        b"NaN",
        b"Infinity",
        b"-Infinity",
        b"true",
        b"false",
        b"null",
        b"9" * 4301,
        b'"\\udfff"',
        b'"\\ud800"',
        b'"\\n"',
        b'{"n":0,"n":0}',
        b'{"d":1,"\\u0064":2}',
        b'{"\\ud800":4}',
    ):
        blob = b'{"check":[' + token + b"]}"
        test(
            "literal " + str(len(results)),
            "parser",
            {"primary": lambda: one.parse(blob), "second": lambda: two.decode(blob)},
        )

    targets = [
        "H2-7-3",
        "H2-11-4-cut",
        "H2-13-4",
        "H2-13-6",
        "H2-17-6-cut",
        "H2-17-6-odd",
        "J-11-4-4-cut",
        "J-10-4-4",
        "J-12-6-4",
        "J-17-6-7-cut",
        "H3-6-3",
        "H3-7-4",
        "H3-9-4-cut",
        "H4-6-4",
        "H4-7-4-cut",
        "H4-8-5",
    ]
    for serial, name in enumerate(targets):
        record = index[name]
        meta = record["statement"]
        original = (directory / (name + ".json")).read_bytes()
        good = one.parse(original)
        one.bind(original, record)
        two.verify(two.decode(original), meta)

        def mutate(kind, edit, reason=None):
            doc = deepcopy(good)
            edit(doc)
            data = dump(doc)
            guard(doc != good, "no-op mutation " + kind)
            test(
                name + " " + kind,
                kind,
                {
                    "primary": lambda: one.audit(one.parse(data), meta),
                    "second": lambda: two.verify(two.decode(data), meta),
                },
                reason,
            )

        def setat(*path):
            def edit(doc):
                for k in path[:-2]:
                    doc = doc[k]
                doc[path[-2]] = path[-1]

            return edit

        mutate("raise upper", setat("statement", "upper", meta["upper"] + 1), "claimed floor")
        mutate("lower upper", setat("statement", "upper", meta["upper"] - 1), "claimed floor")
        mutate("id exchange", setat("statement", "id", targets[serial - 1]), "statement ID")
        mutate("id newline", setat("statement", "id", name + "\n"))
        mutate("false priority", setat("statement", "tag", "N1_provisional"))
        mutate("parameter exchange", setat("statement", "params", 1, meta["params"][1] + 1))
        mutate("false witness label", setat("statement", "witness", "substituted"), "statement binding")
        mutate("bool denominator", setat("den", True))
        mutate("bool coefficient", setat("matrices", "P.0.0", 0, 0, False))
        mutate("zero denominator", setat("den", 0), "denominator")
        mutate("unknown field", setat("extra", 1), "field set")
        mutate("bad primal LP", setat("lp_primal", 0, "-1"), "LP primal")
        mutate("bad dual LP", setat("lp_dual", 0, "-1"), "LP dual")
        mutate("unreduced fraction", setat("lp_dual", 0, "2/2"), "unreduced rational")
        mutate("negative zero", setat("lp_dual", 0, "-0"), "rational syntax")
        mutate("negative zero newline", setat("lp_dual", 0, "-0\n"))
        mutate("zero divisor", setat("lp_dual", 0, "1/0"), "rational syntax")
        mutate("spectral sign", setat("linear", 0, -1), "spectral multiplier")
        mutate("missing multiplier", lambda doc: doc["linear"].pop())
        mutate("missing PSD", lambda doc: doc["matrices"].pop("N.0.0"), "field set")
        mutate("invalid PSD key", setat("matrices", "N.999.999", [[1]]))
        mutate("truncated row", lambda doc: doc["matrices"]["N.0.0"][0].pop())
        mutate(
            "asymmetry",
            setat("matrices", "N.0.0", 0, 1, good["matrices"]["N.0.0"][0][1] + 1),
            "asymmetry",
        )
        mutate(
            "pivot sign",
            setat("matrices", "P.0.0", 0, 0, -abs(good["matrices"]["P.0.0"][0][0]) - 1),
            "negative pivot",
        )

        def bad_schur(doc):
            matrix = doc["matrices"]["N.0.0"]
            dim = len(matrix)
            a = [[0] * dim for _ in range(dim)]
            # Strictly positive original diagonal. After pivot 4, both
            # remaining diagonal entries vanish but the coupling equals -1.
            for i, row in enumerate(((4, 2, 2), (2, 1, 0), (2, 0, 1))):
                a[i][:3] = row
            doc["matrices"]["N.0.0"] = a

        mutate("coupled Schur zeros", bad_schur, "coupled null pivot")

        def bad_zero(doc):
            a = doc["matrices"]["P.0.0"]
            a[0][0] = 0
            a[0][1] = a[1][0] = 1

        mutate("coupled zero", bad_zero, "coupled null pivot")
        mutate("unknown cut", setat("cuts", "T.0.0.0.0.0", 1), "cut inventory")
        if good["cuts"]:
            mutate("negative cut", setat("cuts", next(iter(good["cuts"])), -1), "cut multiplier")
        k = next(iter(good["slacks"]))
        mutate("drop orbit", lambda doc: doc["slacks"].pop(k), "field set")
        mutate("extra orbit", setat("slacks", "999.999.999.999", "0"), "field set")
        mutate("negative advertised slack", setat("slacks", k, "-1"), "slack mismatch")
        mutate(
            "false advertised slack",
            setat("slacks", k, str(Fraction(good["slacks"][k]) + 1)),
            "slack mismatch",
        )
        mutate(
            "corrupt constant",
            setat("matrices", "P.0.0", 0, 0, good["matrices"]["P.0.0"][0][0] + 1),
            "dual constant",
        )
        model = one.Model(meta["params"], meta["level"] != "base")
        if meta["level"] == "odd":
            model.parity(meta["upper"] + 1)

        def weaken(doc, which):
            # Add a PSD outer product and refresh all listed slacks so the
            # checker must fail the actual inequality, even with consistent data.
            a = doc["matrices"]["P.0.0"]
            big = 10**100
            i = model.low
            a[i][i] += big
            if which == "triple":
                a[0][0] += big
                a[0][i] -= big
                a[i][0] -= big
            f, _, _ = one.contract(model, doc["matrices"], doc["linear"], doc["cuts"])
            for x in model.free:
                doc["slacks"][one.label(x)] = str(
                    Fraction(-f[x], doc["den"] * model.obj.get(x, 1)) - int(x in model.obj)
                )

        for which in ["pair", "triple"]:
            mutate(
                which + " inequality", lambda doc: weaken(doc, which), "negative " + which + " slack"
            )
        if good["words"]:
            mutate("duplicate witness", setat("words", 1, good["words"][0]))
            mutate("short witness", lambda doc: doc["words"].pop())
            mutate("bad alphabet", setat("words", 0, "9" + good["words"][0][1:]))
            w = good["words"][0]
            if meta["params"][3]:
                u = list(w)
                i, j = u.index("0"), u.index("1")
                u[i], u[j] = "1", "0"
                near = "".join(u)
            else:
                near = "1" + w[1:]
            mutate("distance violation", setat("words", 1, near), "distance")
    survivors = [r for r in results if "survived" in r.values()]
    counts = dict(Counter(r["kind"] for r in results))
    report = dict(
        total=len(results),
        killed=len(results) - len(survivors),
        survivors=survivors,
        by_type=counts,
        cases=results,
        second_checked=sum("second" in r for r in results),
    )
    (ROOT / "mutation_report.json").write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="ascii"
    )
    guard(len(results) >= 200 and not survivors, "mutation failure " + str(survivors))
    print("Killed", len(results), "of", len(results), "mutations, 0 survivors")


if __name__ == "__main__":
    run()
