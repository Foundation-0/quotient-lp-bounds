/-
Entropy statements checked by whole-number arithmetic, without logarithms.

A table of joint counts lists, for each context, how often each outcome follows. If the grand
total is `N`, the conditional entropy `H` in bits satisfies
`2^(N H) = ∏ (row total)^(row total) / ∏ (entry)^(entry)`.
So `H = p / q` is the whole-number identity `num^q = den^q * 2^(p N)`.
-/
namespace QuotientDichotomy

/-- Sum of a list of naturals. -/
def total (l : List Nat) : Nat := l.foldr (· + ·) 0

/-- Product of a list of naturals. -/
def prod (l : List Nat) : Nat := l.foldr (· * ·) 1

/-- `∏ (row total)^(row total)`. -/
def entNum (t : List (List Nat)) : Nat := prod (t.map fun r => total r ^ total r)

/-- `∏ (entry)^(entry)`. -/
def entDen (t : List (List Nat)) : Nat := prod (t.map fun r => prod (r.map fun n => n ^ n))

/-- The conditional entropy of the table is exactly `p / q` bits. -/
def EntropyIs (t : List (List Nat)) (p q : Nat) : Prop :=
  entNum t ^ q = entDen t ^ q * 2 ^ (p * total (t.map total))

/-- The conditional entropy of the table is strictly more than `p / q` bits. -/
def EntropyAbove (t : List (List Nat)) (p q : Nat) : Prop :=
  entDen t ^ q * 2 ^ (p * total (t.map total)) < entNum t ^ q

instance (t : List (List Nat)) (p q : Nat) : Decidable (EntropyIs t p q) :=
  inferInstanceAs (Decidable (_ = _))

instance (t : List (List Nat)) (p q : Nat) : Decidable (EntropyAbove t p q) :=
  inferInstanceAs (Decidable (_ < _))

/-! ### Merging states can lose entropy -/

/-- A stationary chain on `Fin n`, given by joint counts of consecutive states. -/
def Stationary {n : Nat} (W : Fin n → Fin n → Nat) : Prop :=
  ∀ x, total ((List.finRange n).map (W x)) = total ((List.finRange n).map fun y => W y x)

/-- Count of moves from `x` into the class `c`. -/
def into {n k : Nat} (W : Fin n → Fin n → Nat) (q : Fin n → Fin k) (x : Fin n) (c : Fin k) : Nat :=
  total ((List.finRange n).map fun y => if q y = c then W x y else 0)

/-- Strong lumpability: states of one class have equal probabilities of moving into each class,
written without division. -/
def StronglyLumpable {n k : Nat} (W : Fin n → Fin n → Nat) (q : Fin n → Fin k) : Prop :=
  ∀ x y, q x = q y → ∀ c, into W q x c * total ((List.finRange n).map (W y))
    = into W q y c * total ((List.finRange n).map (W x))

/-- Joint counts of the merged chain. -/
def lumped {n k : Nat} (W : Fin n → Fin n → Nat) (q : Fin n → Fin k) (c d : Fin k) : Nat :=
  total ((List.finRange n).map fun x => if q x = c then into W q x d else 0)

/-- The count table as lists. -/
def rows {n : Nat} (W : Fin n → Fin n → Nat) : List (List Nat) :=
  (List.finRange n).map fun x => (List.finRange n).map (W x)

/-- Two states, each followed by either state equally often. -/
def coin (_ _ : Fin 2) : Nat := 1

/-- **Strong lumping can erase entropy.** The fair coin chain has one bit per step. Merging its
two states is a strong lumping and leaves zero bits. -/
theorem strong_lump_loses_entropy :
    Stationary coin ∧ StronglyLumpable coin (fun _ => (0 : Fin 1)) ∧
      EntropyIs (rows coin) 1 1 ∧ EntropyIs (rows (lumped coin fun _ => (0 : Fin 1))) 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Stationary; decide
  · unfold StronglyLumpable; decide
  · decide
  · decide

/-- State 0 moves to 1 or 2 equally often; both return to 0. -/
def fork (x y : Fin 3) : Nat := if x = 0 then (if y = 0 then 0 else 1) else (if y = 0 then 1 else 0)

/-- Joint counts of the chain watched only at state 0. An excursion `0 → y → 0` is counted when
`y` returns to 0 with certainty. -/
def forkReturn : List (List Nat) :=
  [[total ((List.finRange 3).map fun y => if fork y 1 = 0 ∧ fork y 2 = 0 then fork 0 y else 0)]]

/-- **Skipping deterministic steps can erase a branch.** The chain has half a bit per step, one
bit per two-step excursion. All excursions return after exactly two steps, every skipped state
moves deterministically, and the chain watched at state 0 has zero bits. -/
theorem deterministic_merge_loses_entropy :
    Stationary fork ∧ EntropyIs (rows fork) 1 2 ∧
      forkReturn = [[total ((List.finRange 3).map (fork 0))]] ∧ EntropyIs forkReturn 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Stationary; decide
  · decide
  · decide
  · decide

/-! ### A block boundary that cuts a symbol in two -/

/-- A source symbol: two bits. -/
abbrev Sym := Bool × Bool

/-- Value `0..3` of a symbol. -/
def val (s : Sym) : Nat := 2 * s.1.toNat + s.2.toNat

/-- Transition weights out of 8: moving up by 0, 1, 2, 3 modulo 4 has weight 4, 2, 1, 1. -/
def step (s s' : Sym) : Nat :=
  match (val s' + 4 - val s) % 4 with
  | 0 => 4
  | 1 => 2
  | _ => 1

/-- With the boundary shifted by one bit, an output is the second bit of one symbol together with
the first bit of the next. `tail s ys` is the total weight of source paths that start at `s` and
produce the outputs `ys`. -/
def tail (s : Sym) : List (Bool × Bool) → Nat
  | [] => 1
  | y :: ys =>
    if s.2 = y.1 then
      step s (y.2, false) * tail (y.2, false) ys + step s (y.2, true) * tail (y.2, true) ys
    else 0

/-- Total weight of all source paths that produce the outputs `ys`. The uniform start is
stationary, so these are the joint counts of consecutive outputs. -/
def cnt (ys : List (Bool × Bool)) : Nat :=
  tail (false, false) ys + tail (false, true) ys + tail (true, false) ys + tail (true, true) ys

/-- The four pairs of bits. -/
def pairs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- All output histories of length `k`. -/
def histories : Nat → List (List (Bool × Bool))
  | 0 => [[]]
  | k + 1 => pairs.flatMap fun y => (histories k).map (y :: ·)

/-- Next-output counts after each history of length `k`. -/
def splitTable (k : Nat) : List (List Nat) :=
  (histories k).map fun h => pairs.map fun y => cnt (h ++ [y])

/-- Next-symbol counts when blocks are aligned with symbols. -/
def alignedTable : List (List Nat) := pairs.map fun s => pairs.map (step s)

/-- **Same last output, different forecasts.** After the outputs `(0,0)(0,0)` the next output
starts with bit 0 with probability `2/3`; after `(0,1)(0,0)` with probability `1/2`. Both
histories occur and both end in `(0,0)`. The denominators `8 * cnt h` are the total weights of
one-step continuations. -/
theorem split_forecasts :
    let X (y : Bool × Bool) := cnt [y, (false, false), (false, false)]
      + cnt [y, (false, false), (false, true)]
    let N (y : Bool × Bool) := 8 * cnt [y, (false, false)]
    0 < N (false, false) ∧ 0 < N (false, true) ∧
    3 * X (false, false) = 2 * N (false, false) ∧ 2 * X (false, true) = 1 * N (false, true) ∧
    X (false, false) * N (false, true) ≠ X (false, true) * N (false, false) := by
  decide

/-- **Order 1 loses, order 2 does not.** Aligned blocks carry exactly `7/4` bits per symbol. The
shifted blocks need strictly more at order 1 and exactly `7/4` at orders 2 and 3. -/
theorem split_entropy :
    EntropyIs alignedTable 7 4 ∧ EntropyAbove (splitTable 1) 7 4 ∧
      EntropyIs (splitTable 2) 7 4 ∧ EntropyIs (splitTable 3) 7 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The order-1 forecasts are all fractions with denominator 64, hence dyadic, though not all
are powers of two: one of them is `3/32`. -/
theorem order_one_forecasts_dyadic :
    (∀ y ∈ pairs, ∀ z ∈ pairs, 8 * cnt [y] ∣ 64 * cnt [y, z]) ∧
    ∃ y ∈ pairs, ∃ z ∈ pairs, 32 * cnt [y, z] = 3 * (8 * cnt [y]) := by
  decide +kernel

/-- Two consecutive outputs `y, y'` pin down the source symbol between them. -/
theorem tail_two (s : Sym) (y y' : Bool × Bool) (t : List (Bool × Bool)) :
    tail s (y :: y' :: t) =
      (if s.2 = y.1 then step s (y.2, y'.1) else 0) * tail (y.2, y'.1) (y' :: t) := by
  obtain ⟨b, a⟩ := y
  obtain ⟨b', a'⟩ := y'
  by_cases h : s.2 = b
  · cases b' <;> simp [tail, h]
  · simp [tail, h]

/-- Weight of a history that ends in `y, y'`, factored at the symbol they pin down. -/
theorem tail_factor (h : List (Bool × Bool)) (y y' : Bool × Bool) :
    ∀ s, ∃ g, ∀ t, tail s (h ++ y :: y' :: t) = g * tail (y.2, y'.1) (y' :: t) := by
  induction h with
  | nil => intro s; exact ⟨_, fun t => tail_two s y y' t⟩
  | cons z h ih =>
    intro s
    obtain ⟨g0, h0⟩ := ih (z.2, false)
    obtain ⟨g1, h1⟩ := ih (z.2, true)
    by_cases hs : s.2 = z.1
    · refine ⟨step s (z.2, false) * g0 + step s (z.2, true) * g1, fun t => ?_⟩
      rw [List.cons_append, tail, ite_eq_left hs, h0, h1, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    · exact ⟨0, fun t => by simp [tail, hs]⟩

theorem cnt_factor (h : List (Bool × Bool)) (y y' : Bool × Bool) :
    ∃ g, ∀ t, cnt (h ++ y :: y' :: t) = g * tail (y.2, y'.1) (y' :: t) := by
  obtain ⟨g1, h1⟩ := tail_factor h y y' (false, false)
  obtain ⟨g2, h2⟩ := tail_factor h y y' (false, true)
  obtain ⟨g3, h3⟩ := tail_factor h y y' (true, false)
  obtain ⟨g4, h4⟩ := tail_factor h y y' (true, true)
  refine ⟨g1 + g2 + g3 + g4, fun t => ?_⟩
  unfold cnt; rw [h1, h2, h3, h4, Nat.add_mul, Nat.add_mul, Nat.add_mul]

/-- **Order 2 is enough for every longer history.** For any earlier outputs `h`, the last two
outputs give the same forecast of any continuation `t` as the full history. -/
theorem order_two_sufficient (h : List (Bool × Bool)) (y y' : Bool × Bool)
    (t : List (Bool × Bool)) :
    cnt (h ++ y :: y' :: t) * cnt [y, y'] = cnt (h ++ [y, y']) * cnt (y :: y' :: t) := by
  obtain ⟨g, hg⟩ := cnt_factor h y y'
  obtain ⟨g', hg'⟩ := cnt_factor [] y y'
  have e1 := hg t; have e2 := hg []
  have e3 := hg' t; have e4 := hg' []
  simp only [List.nil_append] at e3 e4
  rw [e1, e2, e3, e4]
  ac_rfl

end QuotientDichotomy
