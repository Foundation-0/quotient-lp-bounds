# Ring loading and signed cut discrepancy

Ahraz Arifuddin

This clean-room study addresses the local uncrossing step flagged in
PALOMAR-2026-12-15-000068 for Schrijver, Seymour and Winkler,
*The ring loading problem* (1998). The Lean results cover one exchange with
arbitrary background traffic and the one-dimensional signing problem.
Iteration to a global routing normal form is outside the proof.

## Exchange on a cycle

Edge i runs from i to i+1 modulo n. A demand d contributes x on its clockwise
arc A and d−x elsewhere. For two arcs A and B, changing (x,y) to (x+t,y−t)
changes each edge load by **2t (1_A − 1_B)**. Both routes contribute to
the change. The load is unchanged outside the symmetric difference.

* For A contained in B, take t = min(d−x,y).
* For disjoint arcs, use the complementary arc of B with split f−y, where
  f is the second demand. In the original coordinates take (x+t,y+t)
  with t = min(d−x,f−y). Only edges outside both arcs lose load.

For interior splits both moves reach a boundary and weakly decrease every
load, hence also the maximum. Opposite shifts in the original coordinates
can fail for disjoint arcs. On a four-cycle take unit demands on edges 0
and 2 with half splits. Every load starts at 1. Either opposite boundary
move raises one load to 2.

## Signed cuts

For each pair u,v ≥ 0 with u+v ≤ 1 choose v or −u. Let P be the prefix
sum, S the total and D the maximum absolute prefix-minus-suffix difference.

* `PrefixSuffix.lean` proves the cut identity 2P−S, the lower bound
  max P − min P ≤ D and invariance under simultaneous negation.
* `Minimax.lean` proves max(|a+b|,|a−b|) = |a|+|b|. For one or two pairs
  the minimum is the sum of the individual min(u,v) values. Half splits
  attain the worst cases 1/2 and 1 for every signing.
* `Greedy.lean` chooses v when P+v ≤ 1/2 and −u otherwise. The candidates
  differ by at most 1, so the fallback stays above −1/2. Every prefix,
  including S, stays in the closed half-unit band. Thus D ≤ 3/2.

## Exact arithmetic and verification

`Arithmetic.lean` uses signed numerators. Choose a positive h so that 2h
clears all denominators of the finite input. Interpret Q(p,n) as
(p−n)/(2h), take H = Q(h,0), and read `twice H` as one. The relation
`≃ₚ` compares values by cross addition, allowing multiple representations.
The homogeneous proofs work for every scale and use only Lean 4.36.0 Init.

Run from this directory with the pinned toolchain available.

```sh
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_ring_loading_uncrossing.py | cmp RING_LOADING_CERT.json -
done
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh RingLoading
```

The verifier recomputes four groups of checks and compares the serialized
bytes with the checked-in certificate. The three-pair maximum of 1 applies
to the listed grids only. Larger searches are finite experiments.
