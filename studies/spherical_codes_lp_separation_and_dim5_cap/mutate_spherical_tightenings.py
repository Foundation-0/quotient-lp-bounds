"""Run paired source mutants, data mutants, and crash controls in isolated processes."""

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


PRIMARY = "verify_spherical_tightenings.py"
ORACLE = "independent_oracle.py"
ENGINES = (PRIMARY, ORACLE)
SCRIPTS = (*ENGINES, "mutate_spherical_tightenings.py", "verify_bundle.py")
CERTIFICATE = "CERTIFICATES.json"


class AuditFailure(Exception):
    pass


def insist(condition, message):
    if not condition:
        raise AuditFailure(message)


def put(container, key, value):
    container[key] = value


def reject_float(token):
    raise AuditFailure("float in JSON data")


def checked_root(path):
    absolute = Path(os.path.abspath(path))
    current = Path(absolute.anchor)
    for part in absolute.parts[1:]:
        current = current.joinpath(part)
        insist(not stat.S_ISLNK(os.lstat(current).st_mode), "root path contains a symlink")
    insist(stat.S_ISDIR(os.lstat(absolute).st_mode), "root must be a directory")
    root = absolute.resolve()
    for variable in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(variable)
        if value:
            insist(not Path(value).resolve().is_relative_to(root), "temporary directory inside root")
    temp = Path(tempfile.gettempdir()).resolve()
    insist(not temp.is_relative_to(root), "temporary directory inside root")
    return root, temp


def exact_ast(source):
    allowed_modules = {"argparse", "ast", "concurrent.futures", "fractions",
                       "functools", "hashlib", "json", "math", "os", "pathlib",
                       "shutil", "stat", "subprocess", "sys", "tempfile"}
    forbidden_names = {"float", "complex", "decimal", "numpy", "scipy",
                       "eval", "exec", "compile", "__import__", "getattr", "pow",
                       "vars", "globals", "locals", "__builtins__"}
    forbidden_attributes = {"sqrt", "cos", "sin", "exp", "log"}
    tree = ast.parse(source)
    modules = {"math": "math", "json": "json"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            insist(all(name.name in allowed_modules for name in node.names), "AST import")
            for name in node.names:
                modules[name.asname or name.name.split(".")[0]] = name.name
        if isinstance(node, ast.ImportFrom):
            insist(not node.level and node.module in allowed_modules, "AST import")
            for alias in node.names:
                modules[alias.asname or alias.name] = node.module + "." + alias.name
            if node.module == "math":
                insist(all(alias.name == "isqrt" for alias in node.names), "AST math import")
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            insist(type(node.value) in (int, bool, str, bytes, type(None)), "AST numeric literal")
        if isinstance(node, ast.Name):
            insist(node.id not in forbidden_names, "AST forbidden name")
        if isinstance(node, ast.Attribute):
            insist(node.attr not in forbidden_names | forbidden_attributes, "AST forbidden attribute")
            insist(not (node.attr.startswith("__") and node.attr.endswith("__")),
                   "AST dunder attribute")
            if isinstance(node.value, ast.Name) and modules.get(node.value.id) == "math":
                insist(node.attr == "isqrt", "AST math attribute")
        if isinstance(node, ast.Call):
            function = node.func
            json_call = False
            if isinstance(function, ast.Attribute) and isinstance(function.value, ast.Name):
                json_call = (modules.get(function.value.id) == "json"
                             and function.attr in ("load", "loads"))
            elif isinstance(function, ast.Name):
                json_call = modules.get(function.id) in ("json.load", "json.loads")
            if json_call:
                insist(any(keyword.arg == "parse_float" for keyword in node.keywords),
                       "AST JSON float parse")
        if isinstance(node, ast.BinOp):
            insist(not isinstance(node.op, ast.Div), "AST true division")
            if isinstance(node.op, ast.Pow):
                insist(isinstance(node.right, ast.Constant) and type(node.right.value) is int
                       and node.right.value >= 0, "AST exponent")
        if isinstance(node, ast.AugAssign):
            insist(not isinstance(node.op, (ast.Div, ast.Pow)), "AST augmented arithmetic")
        insist(not isinstance(node, ast.Assert), "AST optimization-dependent check")


def scanner_controls():
    controls = ("1.25", "float", "float(1)", "1 / 2", "v /= 2", "2 ** -1",
                "v **= -1", "2 ** exponent", "1j", "math.sqrt(2)", "math.cos(2)",
                "math.sin(2)", "math.exp(2)", "math.log(2)", "from math import sqrt",
                "import decimal", "import numpy", "import scipy",
                "import math as m\nm.tan(1)", "import math as m\nm.hypot(3, 4)",
                "from math import tan", "x.__truediv__(y)", "json.loads('0.5')",
                "import json as j\nj.loads('0.5')", "vars(__builtins__)['eval']",
                "eval('1')", "exec('x = 1')", "compile('1', 's', 'eval')",
                "__import__('os')", "getattr(x, 'y')", "pow(2, 3)", "assert True")
    for injected in controls:
        try:
            exact_ast(injected)
        except AuditFailure:
            continue
        raise AuditFailure("scanner accepted " + injected)
    exact_ast("from fractions import Fraction\nx = Fraction(1, 2) * 3**2\ny = 3 // 2\n")
    return len(controls)


def engine_command(script, root):
    return [sys.executable, "-I", "-B", *["-O"]*sys.flags.optimize,
            *["-W" + option for option in sys.warnoptions],
            str(script), "--pure-math", "--root", str(root)]


def run_engine(script, root):
    return subprocess.run(engine_command(script, root), cwd=root, capture_output=True,
                          check=False, timeout=180)


def replace_once(text, old, new):
    insist(text.count(old) == 1, "source edit does not identify one active site")
    return text.replace(old, new, 1)


# Every pair expresses the same error through the two independent implementations.
# The suffix identifies the live mathematical obligation that must fail.
SEMANTIC = (
    ("Gegenbauer normalization",
     ("previous, current = Q(1), x", "previous, current = Q(2), x", "Gegenbauer normalization"),
     ("Fr(coefficient, normalizer) for coefficient",
      "Fr(2*coefficient, normalizer) for coefficient", "Gegenbauer normalization")),
    ("Gegenbauer sign",
     ("* (x * current - previous)", "* (x * current + previous)", "Gegenbauer recurrence"),
     ("(exponent - degree) * (exponent + degree + dimension - 2)",
      "(degree - exponent) * (exponent + degree + dimension - 2)", "Gegenbauer recurrence")),
    ("inward tail rounding",
     ("math.isqrt(target // 1) + 1", "math.isqrt(target // 1)", "tail outward rounding"),
     ("1 + math.isqrt(n // d)", "math.isqrt(n // d)", "tail outward rounding")),
    ("missing tail coordinate",
     ("energy = b*b + Q((a - x*b)**2, gap)", "energy = b*b", "tail energy identity"),
     ("norm = present**2 + Fr(residual**2, h)", "norm = present**2", "tail norm identity")),
    ("wrong tail contraction rate",
     ("lam = Q(FIRST_TAIL, FIRST_TAIL + dimension - 2)",
      "lam = Q(FIRST_TAIL + 1, FIRST_TAIL + dimension - 1)", "tail energy identity"),
     ("ratio = Fr(TAIL, TAIL + dimension - 2)",
      "ratio = Fr(TAIL + 1, TAIL + dimension - 1)", "tail initial step")),
    ("higher ambient cosine",
     ('s = rat(cap["s"])', 's = rat(cap["s"]) + Q(1, 100)', "projection dimensions and cosines"),
     ('"previous_cutoff", "boundary_delta"))\n    need(type(dimension)',
      '"previous_cutoff", "boundary_delta"))\n    s += Fr(1, 100)\n    need(type(dimension)',
      "projection dimensions and cosines")),
    ("higher local count",
     ('maximum = integer(cap["max_neighbors"], 1, 100)',
      'maximum = integer(cap["max_neighbors"], 1, 100) + 1', "projected integer ceiling"),
     ('count = cap["max_neighbors"]', 'count = cap["max_neighbors"] + 1', "projected integer ceiling")),
    ("changed radial square",
     ('square = rat(cap["cutoff_sq"])', 'square = rat(cap["cutoff_sq"]) + Q(1, 500)',
      "cap contact equation"),
     ('"previous_cutoff", "boundary_delta"))\n    need(type(dimension)',
      '"previous_cutoff", "boundary_delta"))\n    h += Fr(1, 500)\n    need(type(dimension)',
      "cap contact equation")),
    ("wrong Gram determinant localizer",
     ("(2,mul(U,mul(V,T)))", "(1,mul(U,mul(V,T)))", "triangle identity"),
     ("(1, 1, 1): 2, (2, 0, 0): -1", "(1, 1, 1): 1, (2, 0, 0): -1", "triangle identity")),
    ("missing repeated-pair harmonics",
     ("pair = add((1, pair), (1, mul(power, diag)))",
      "pair = add((1, pair), (1, mul(power, diag))) if k == 0 else pair", "pair identity"),
     ("subst_uni(kernel, pattern)", "subst_uni(build_Hraw(dimension, 0, harmonics[:1]), pattern)",
      "pair identity")),
    ("positive-degree diagonal leakage",
     ("        for (i, j, _), v in uv.items():",
      "        for (i, j, _), v in uv.items():\n            value += v if k else 0", "objective"),
     ("b11 + sum(kernel.values())", "b11 + sum(kernel.values()) + harmonics[1][0][0]",
      "SDP objective and floor")),
    ("half-sized dilation",
     ("factor = 1 + margin", "factor = 1 + Q(margin, 2)", "strict objective lift"),
     ("scaled_mass = off_diagonal * (1 + margin)",
      "scaled_mass = off_diagonal * (1 + Fr(margin, 2))", "strict objective lift")),
    ("cap derivative sign",
     ("derivative = add((-1, mul(V, residual)), (1, mul(U, numerator)))",
      "derivative = add((-1, mul(V, residual)), (-1, mul(U, numerator)))",
      "cap derivative identity"),
     ("(0, 0, 1): 2*s", "(0, 0, 1): s", "cap squared quotient identity")),
)


CRASH_TYPES = ("OSError", "ValueError", "KeyError", "ZeroDivisionError", "TypeError", "RuntimeError")
CRASH_SITES = (
    "def tail_radius(dimension, x, w, values):\n",
    "def tail_bound(dimension, node, weight, chain):\n",
)


def rejected(result, kind, reason):
    return (result.returncode == 1 and not result.stderr
            and result.stdout == ("REJECT " + kind + " " + reason + "\n").encode("ascii"))


def source_trials(root, temp, sources):
    trials = []
    for name, *edits in SEMANTIC:
        for engine, (original, altered, expected) in zip(ENGINES, edits, strict=True):
            mutant = replace_once(sources[engine], original, altered)
            trials.append((name, engine, mutant, expected, False))
    for engine, site in zip(ENGINES, CRASH_SITES, strict=True):
        for exception in CRASH_TYPES:
            injected = site + '    raise ' + exception + '("injected mathematical crash")\n'
            mutant = replace_once(sources[engine], site, injected)
            trials.append((exception, engine, mutant, exception, True))

    misclassified = []

    def exercise(trial):
        name, engine, source, expected, crash = trial
        with tempfile.TemporaryDirectory(dir=temp, prefix="sphere-source-") as scratch:
            script = Path(scratch).joinpath(engine)
            script.write_text(source, encoding="ascii")
            result = run_engine(script, root)
        if crash:
            description = "injected mathematical crash"
            if expected == "KeyError":
                description = repr(description)
            last_line = (expected + ": " + description + "\n").encode("ascii")
            guard = b"in tail_radius" if engine == PRIMARY else b"in tail_bound"
            clean = (result.returncode == 1 and not result.stdout
                     and guard in result.stderr and result.stderr.endswith(last_line))
            if not clean:
                misclassified.append(engine + " " + name)
        else:
            insist(rejected(result, "algebra", expected), engine + ": " + name + " gave "
                   + repr((result.returncode, result.stdout[:160], result.stderr[:160])))

    with ThreadPoolExecutor(max_workers=4) as workers:
        list(workers.map(exercise, trials))
    return (len(ENGINES)*len(SEMANTIC), len(ENGINES)*len(CRASH_TYPES),
            len(misclassified))


def data_trials(root, temp):
    raw = root.joinpath(CERTIFICATE).read_bytes()

    def changed_document(edit):
        data = json.loads(raw, parse_float=reject_float)
        edit(data)
        return (json.dumps(data, ensure_ascii=True, separators=(",", ":")) + "\n").encode("ascii")

    def first(data):
        return data["cases"]["s13"]

    def change_gram(data, field, index):
        row = first(data)["sdp"][field][index][0]
        row[0] = str(Fraction(row[0]) + 1)

    trials = (
        ("missing row", lambda doc: doc["cases"].pop("s13"), "algebra", "portfolio coverage", None),
        ("atom above cosine", lambda doc: put(first(doc)["atoms"][0], 0, "1"),
         "algebra", "dual support or weight", None),
        ("zero atom weight", lambda doc: put(first(doc)["atoms"][0], 1, "0"),
         "algebra", "dual support or weight", None),
        ("extra LP mass", lambda doc: put(first(doc), "mass", 14),
         "algebra", "companion row parameters", None),
        ("misreported margin", lambda doc: put(first(doc), "margin", "1/4"),
         "algebra", "reported exact margin", None),
        ("negative diagonal", lambda doc: put(first(doc)["sdp"]["B"][0], 0, "-1"),
         "algebra", "negative LDL pivot", "positive semidefinite Gram block"),
        ("pair Gram identity", lambda doc: change_gram(doc, "P", 0),
         "algebra", "pair identity", None),
        ("triangle Gram identity",
         lambda doc: put(first(doc)["sdp"]["G"]["G00"][0], 0,
                         str(Fraction(first(doc)["sdp"]["G"]["G00"][0][0]) + 1)),
         "algebra", "triangle identity", None),
        ("shifted threshold", lambda doc: put(doc["cap"], "cutoff_sq", "19/100"),
         "algebra", "cap contact equation", None),
        ("noncanonical rational", lambda doc: put(first(doc)["atoms"][0], 0, "-0"),
         "input", "noncanonical rational", None),
    )

    def check_payload(name, payload, kind, answer, second_answer=None):
        with tempfile.TemporaryDirectory(dir=temp, prefix="sphere-data-") as scratch:
            trial_root = Path(scratch)
            trial_root.joinpath(CERTIFICATE).write_bytes(payload)
            for engine, expected in zip(ENGINES, (answer, second_answer or answer), strict=True):
                result = run_engine(root.joinpath(engine), trial_root)
                insist(rejected(result, kind, expected), engine + ": " + name + " gave "
                       + repr((result.returncode, result.stdout[:160], result.stderr[:160])))

    with ThreadPoolExecutor(max_workers=4) as workers:
        def exercise(trial):
            name, edit, kind, answer, other = trial
            check_payload(name, changed_document(edit), kind, answer, other)

        list(workers.map(exercise, trials))
    check_payload("duplicate object key", b'{"cap":0,' + raw[1:], "input", "duplicate key")
    check_payload("nonintegral JSON token", b'{"token":0.5,' + raw[1:],
                  "input", "forbidden JSON number", "only integer JSON numbers are allowed")
    return len(trials) + 2


def symlink_controls(root, temp):
    controls = 0
    with tempfile.TemporaryDirectory(dir=temp, prefix="sphere-link-") as scratch:
        base = Path(scratch)
        real = base.joinpath("real")
        real.mkdir()
        real.joinpath("inner").mkdir()
        base.joinpath("link").symlink_to(real, target_is_directory=True)
        for name in SCRIPTS:
            extra = ["--check"] if name == "verify_bundle.py" else []
            for target in (base.joinpath("link"), base.joinpath("link").joinpath("inner")):
                command = [sys.executable, "-I", "-B", str(root.joinpath(name)),
                           *extra, "--root", str(target)]
                result = subprocess.run(command, cwd=base, capture_output=True,
                                        check=False, timeout=60)
                insist(result.returncode == 1 and not result.stderr
                       and result.stdout.startswith(b"REJECT "),
                       name + ": symlinked root path accepted")
                controls += 1
    return controls


def audit(root, temp):
    sources = {}
    for name in SCRIPTS:
        path = root.joinpath(name)
        insist(stat.S_ISREG(os.lstat(path).st_mode), "script must be a regular file")
        sources[name] = path.read_bytes().decode("ascii")
        exact_ast(sources[name])
    ast_controls = scanner_controls()

    def baseline(engine):
        result = run_engine(root.joinpath(engine), root)
        insist(result.returncode == 0 and not result.stderr, "clean engine failed " + engine
               + " " + repr(result.stdout[:160] + result.stderr[:160]))
        return result.stdout

    with ThreadPoolExecutor(max_workers=2) as workers:
        primary, oracle = workers.map(baseline, ENGINES)
    insist(primary == oracle, "independent exact results disagree")
    mutations, crashes, crash_as_kill = source_trials(root, temp, sources)
    data = data_trials(root, temp)
    links = symlink_controls(root, temp)
    return dict(proofs=json.loads(primary, parse_float=reject_float),
                semantic_pairs=len(SEMANTIC),
                semantic_mutants=mutations, certificate_mutants=data,
                certificate_rejections=data*len(ENGINES), crash_controls=crashes,
                crash_as_kill=crash_as_kill, ast_scanned=len(SCRIPTS),
                ast_controls=ast_controls, symlink_controls=links)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent, type=Path)
    args = parser.parse_args()
    try:
        insist(sys.version_info >= (3, 10) and os.name == "posix", "unsupported platform")
        result = audit(*checked_root(args.root))
    except (AuditFailure, OSError, SyntaxError, subprocess.TimeoutExpired) as exc:
        print("REJECT audit", exc)
        return 1
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
