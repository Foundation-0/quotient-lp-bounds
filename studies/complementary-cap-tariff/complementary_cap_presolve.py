"""One sparse pass for forced coordinates of max c.x + offset, Ax <= b, x >= 0.

A certificate is a positive zero combination of original inequalities. Each
singleton in that combination is tight. Negative row -j-1 means -x[j] <= 0.
No optimization or guesses about active constraints are used in detection.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q


def rational(x: int | Q) -> Q:
    if type(x) not in (int, Q):
        raise ValueError("expected int or Fraction")
    return Q(x)


@dataclass(frozen=True)
class Row:
    a: dict[int, Q]
    b: Q

    def __post_init__(self):
        if any(type(j) is not int or j < 0 for j in self.a):
            raise ValueError("invalid column")
        # Check types before dropping zeros (including False).
        clean = {j: rational(c) for j, c in self.a.items()}
        object.__setattr__(self, "a", {j: c for j, c in clean.items() if c})
        object.__setattr__(self, "b", rational(self.b))


@dataclass(frozen=True)
class LP:
    cost: tuple[Q, ...]
    rows: tuple[Row, ...]
    offset: Q = Q(0)

    def __post_init__(self):
        object.__setattr__(self, "cost", tuple(map(rational, self.cost)))
        object.__setattr__(self, "rows", tuple(self.rows))
        object.__setattr__(self, "offset", rational(self.offset))
        if any(j >= len(self.cost) for row in self.rows for j in row.a):
            raise ValueError("column outside LP")

    def value(self, x):
        if len(x) != len(self.cost) or any(rational(v) < 0 for v in x):
            raise ValueError("point outside orthant")
        for i, row in enumerate(self.rows):
            if sum(a*x[j] for j, a in row.a.items()) > row.b:
                raise ValueError(f"violated row {i}")
        return self.offset + sum(a*v for a, v in zip(self.cost, x))


@dataclass(frozen=True)
class Block:
    row: int
    # Positive multipliers of singleton bounds, aggregate multiplier 1.
    bounds: tuple[tuple[int, Q], ...]


@dataclass(frozen=True)
class Reduction:
    lp: LP
    blocks: tuple[Block, ...]
    fixed: dict[int, Q]
    live: tuple[int, ...]

    def lift(self, x):
        if len(x) != len(self.live):
            raise ValueError("wrong dimension")
        point = {**self.fixed, **dict(zip(self.live, x))}
        return tuple(point[j] for j in range(len(point)))


def detect(lp: LP) -> tuple[Block, ...]:
    """Match a multi-column row at its box minimum, including scaled caps."""
    lower = [(Q(0), -j-1, Q(-1)) for j in range(len(lp.cost))]
    upper = {}
    for i, row in enumerate(lp.rows):
        if len(row.a) != 1:
            continue
        (j, c), = row.a.items()
        v = row.b/c
        if c > 0 and (j not in upper or upper[j][0] > v):
            upper[j] = v, i, c
        if c < 0 and v > lower[j][0]:
            lower[j] = v, i, c
    blocks = []
    for i, row in enumerate(lp.rows):
        if len(row.a) < 2:
            continue
        total, terms = Q(0), []
        for j, c in row.a.items():
            if c < 0 and j not in upper:
                break
            v, source, slope = lower[j] if c > 0 else upper[j]
            terms.append((source, -c/slope))
            total += c*v
        else:
            if total == row.b:
                blocks.append(Block(i, tuple(terms)))
    return tuple(blocks)


def check_blocks(lp: LP, blocks: tuple[Block, ...]) -> dict[int, Q]:
    """Replay Farkas sums independently of how bounds were selected.

    Removing any one singleton term and dividing by its positive weight
    gives its reverse inequality. The other terms need only be stored once.
    """
    fixed, used = {}, set()
    for block in blocks:
        i = block.row
        if type(i) is not int or not 0 <= i < len(lp.rows) or i in used:
            raise ValueError("invalid or repeated aggregate")
        used.add(i)
        row = lp.rows[i]
        residual, rhs = row.a.copy(), row.b
        if len(residual) < 2:
            raise ValueError("missing aggregate")
        for k, weight in block.bounds:
            if type(k) is not int or rational(weight) <= 0:
                raise ValueError("bad singleton index or weight")
            if -len(lp.cost) <= k < 0:
                j, a, b = -1-k, Q(-1), Q(0)
            elif 0 <= k < len(lp.rows) and len(lp.rows[k].a) == 1:
                (j, a), = lp.rows[k].a.items()
                b = lp.rows[k].b
            else:
                raise ValueError("missing singleton")
            if j not in residual or residual.pop(j) + weight*a:
                raise ValueError("uncancelled column")
            rhs += weight*b
            v = b/a
            if v < 0 or fixed.setdefault(j, v) != v:
                raise ValueError("incompatible forced values")
        if residual or rhs:
            raise ValueError("Farkas sum differs from 0 <= 0")
    return fixed


def substitute(lp: LP, blocks: tuple[Block, ...]) -> Reduction:
    """Validate proofs before substitution. Preserve the objective constant."""
    fixed = check_blocks(lp, blocks)
    live = tuple(j for j in range(len(lp.cost)) if j not in fixed)
    if not fixed:
        return Reduction(lp, blocks, fixed, live)
    idx = {j: k for k, j in enumerate(live)}
    rows = []
    for row in lp.rows:
        rhs = row.b - sum(c*fixed[j] for j, c in row.a.items() if j in fixed)
        a = {idx[j]: c for j, c in row.a.items() if j in idx}
        if a:
            rows.append(Row(a, rhs))
        elif rhs < 0:
            raise ValueError("infeasible constant after substitution")
    offset = lp.offset + sum(lp.cost[j]*v for j, v in fixed.items())
    small = LP(tuple(lp.cost[j] for j in live), tuple(rows), offset)
    return Reduction(small, blocks, fixed, live)


def presolve(lp: LP) -> Reduction:
    return substitute(lp, detect(lp))



def add_consequences(lp: LP, additions: tuple[tuple[int, int], ...]) -> LP:
    """Replay a row-addition proof DAG. Each new row has two earlier parents."""
    rows = list(lp.rows)
    for i, j in additions:
        if any(type(t) is not int or not 0 <= t < len(rows) for t in (i, j)):
            raise ValueError("unknown parent row")
        a = rows[i].a.copy()
        for col, value in rows[j].a.items():
            a[col] = a.get(col, 0)+value
        rows.append(Row(a, rows[i].b+rows[j].b))
    return LP(lp.cost, tuple(rows), lp.offset)


def path_cap_proof(lp: LP, path_pairs: dict[tuple[int, int], int], n: int):
    """Optional triangle preprocessing for a supplied ordered metric path.

    Derive each chord cap from a shorter chord and the next edge, and each
    prefix floor from the long edge floor and suffix cap. O(n^2) additions.
    Omit this pass on general sparse graphs or when the total has slack.
    """
    if n < 3:
        return ()
    lookup = {}
    for i, row in enumerate(lp.rows):
        if len(row.a) in (1, 3):
            key = frozenset(row.a.items())
            if key not in lookup or row.b < lp.rows[lookup[key]].b:
                lookup[key] = i

    def bound(i, j, sign):
        return lookup[frozenset([(path_pairs[i, j], sign)])]

    def triangle(i, p, j):
        return lookup[frozenset([(path_pairs[i, j], 1), (path_pairs[i, p], -1),
                                 (path_pairs[p, j], -1)])]

    proof = []

    def combine(i, j):
        proof.append((i, j))
        return len(lp.rows)+len(proof)-1

    last = n-1
    cap = {(i, i+1): bound(i, i+1, 1) for i in range(last)}
    floor = bound(0, last, -1)
    if lp.rows[floor].b+sum(lp.rows[i].b for i in cap.values()) != 0:
        return ()
    for length in range(2, last):
        for i in range(n-length):
            j = i+length
            pair = combine(triangle(i, j-1, j), cap[i, j-1])
            cap[i, j] = combine(pair, cap[j-1, j])
    for j in range(2, last):
        combine(combine(triangle(0, j, last), floor), cap[j, last])
    return tuple(proof)
