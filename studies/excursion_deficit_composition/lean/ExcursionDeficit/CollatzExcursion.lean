/-
The 3x+1 shortcut map as an instance of the L-step excursion program.

Vertices are residues mod 2^k. An odd step has weight `-r`, an even step has weight `d`.
The intended reading is `r = log (3/2)`, `d = log 2`; the only facts used about them are
`0 < r`, `r ≤ d` (that is 3 ≤ 2^2) and `d < r + r` (that is 2^3 < 3^2).

Imports the `ExcursionDeficit` study of quotient-lp-bounds (PR #19). Lean core only, no Mathlib.
-/
import ExcursionDeficit.Dichotomy

namespace ExcursionDeficit.Collatz

/-- Shortcut 3x+1 map. -/
def T (n : Nat) : Nat := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

/-- `orbit i n` is the `i`-th iterate of `T` at `n`. -/
def orbit : Nat → Nat → Nat
  | 0, n => n
  | i + 1, n => orbit i (T n)

theorem T_odd {n : Nat} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by simp [T, h]
theorem T_even {n : Nat} (h : n % 2 = 0) : T n = n / 2 := by simp [T, h]

theorem orbit_add (i j n : Nat) : orbit (i + j) n = orbit i (orbit j n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact ih (T n)

/-! ### Concrete orbits: the two families -/

/-- Shadowing `-1`: from `x + 1 = 2^m * y` the first `m` steps are odd and multiply `x + 1` by `3/2`. -/
theorem ones_run (m : Nat) : ∀ {x y : Nat}, x + 1 = 2 ^ m * y →
    (∀ i, i < m → orbit i x % 2 = 1) ∧ orbit m x + 1 = 3 ^ m * y := by
  induction m with
  | zero => intro x y h; exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), by simpa [orbit] using h⟩
  | succ m ih =>
    intro x y h
    have h2 : x + 1 = 2 * (2 ^ m * y) := by rw [h, Nat.pow_succ]; ac_rfl
    have hodd : x % 2 = 1 := by omega
    have hT : T x + 1 = 2 ^ m * (3 * y) := by
      have h3 : 2 ^ m * (3 * y) = 3 * (2 ^ m * y) := by ac_rfl
      rw [T_odd hodd, h3]; omega
    obtain ⟨g1, g2⟩ := ih hT
    refine ⟨?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hodd
      | succ i => exact g1 i (by omega)
    · show orbit m (T x) + 1 = _
      rw [g2, Nat.pow_succ]; ac_rfl

/-- One turn around the shadow of the cycle `-5, -7, -10`: parities odd, odd, even. -/
theorem neg_five_turn {x y : Nat} (h : x + 5 = 8 * y) :
    x % 2 = 1 ∧ T x % 2 = 1 ∧ T (T x) % 2 = 0 ∧ T (T (T x)) + 5 = 9 * y := by
  have h1 : x % 2 = 1 := by omega
  have e1 : T x = (3 * x + 1) / 2 := T_odd h1
  have h2 : T x % 2 = 1 := by rw [e1]; omega
  have e2 : T (T x) = (3 * T x + 1) / 2 := T_odd h2
  have h3 : T (T x) % 2 = 0 := by rw [e2, e1]; omega
  have e3 : T (T (T x)) = T (T x) / 2 := T_even h3
  exact ⟨h1, h2, h3, by rw [e3, e2, e1]; omega⟩

/-- Shadowing `-5`: runs of odd steps never exceed two, yet `x + 5` grows by `(9/8)^m`. -/
theorem neg_five_growth (m : Nat) : ∀ {x y : Nat}, x + 5 = 8 ^ m * y →
    orbit (3 * m) x + 5 = 9 ^ m * y := by
  induction m with
  | zero => intro x y h; simpa [orbit] using h
  | succ m ih =>
    intro x y h
    have h2 : x + 5 = 8 * (8 ^ m * y) := by rw [h, Nat.pow_succ]; ac_rfl
    have hT : T (T (T x)) + 5 = 8 ^ m * (9 * y) := by
      rw [(neg_five_turn h2).2.2.2]; ac_rfl
    have h3 : 3 * (m + 1) = 3 * m + 3 := by omega
    rw [h3, orbit_add]
    show orbit (3 * m) (T (T (T x))) + 5 = _
    rw [ih hT, Nat.pow_succ]; ac_rfl

/-- **Finite-memory gauges fail inside runs of length two.** The gauge may read the residue
mod `2^k` and the current run length, and still one of the three steps increases `n * g`. -/
theorem gauge_fails (k : Nat) (g : Nat → Nat → Nat) (hg : ∀ a i, 0 < g a i) :
    ∃ n, 0 < n ∧ n % 2 = 1 ∧ T n % 2 = 1 ∧ T (T n) % 2 = 0 ∧
      ¬ (T n * g (T n % 2 ^ k) 1 ≤ n * g (n % 2 ^ k) 0 ∧
         T (T n) * g (T (T n) % 2 ^ k) 2 ≤ T n * g (T n % 2 ^ k) 1 ∧
         T (T (T n)) * g (T (T (T n)) % 2 ^ k) 0 ≤ T (T n) * g (T (T n) % 2 ^ k) 2) := by
  have hM : 0 < 2 ^ k := Nat.pow_pos (by decide)
  obtain ⟨n, hn⟩ : ∃ n, n + 5 = 8 * 2 ^ k := ⟨8 * 2 ^ k - 5, by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := neg_five_turn hn
  refine ⟨n, by omega, h1, h2, h3, ?_⟩
  rintro ⟨a1, a2, a3⟩
  have hsum : T (T (T n)) = n + 2 ^ k := by omega
  have hcl : T (T (T n)) % 2 ^ k = n % 2 ^ k := by rw [hsum, Nat.add_mod_right]
  have hle := Nat.le_trans a3 (Nat.le_trans a2 a1)
  rw [hcl] at hle
  have := Nat.le_of_mul_le_mul_right hle (hg _ _)
  omega

/-- **What the cap `L = 1` does certify.** If the orbit of `n` never takes two odd steps in
a row, it reaches 1. -/
theorem isolated_odd_reaches_one (n : Nat) (hn : 0 < n)
    (h : ∀ i, orbit i n % 2 = 1 → orbit (i + 1) n % 2 = 0) : ∃ i, orbit i n = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · by_cases ho : n % 2 = 1
      · have e0 : T n % 2 = 0 := h 0 ho
        have e1 : T n = (3 * n + 1) / 2 := T_odd ho
        have e2 : T (T n) = T n / 2 := T_even e0
        obtain ⟨i, hi⟩ := ih (T (T n)) (by omega) (by omega) (fun i => h (i + 2))
        exact ⟨i + 2, hi⟩
      · have e1 : T n = n / 2 := T_even (by omega)
        obtain ⟨i, hi⟩ := ih (T n) (by omega) (by omega) (fun i => h (i + 1))
        exact ⟨i + 1, hi⟩

/-! ### Bounded gauges and arbitrary bounded windows -/

theorem T_ge_odd {n : Nat} (h : n % 2 = 1) : n ≤ T n := by rw [T_odd h]; omega

/-- Along the shadow of `-5`, sizes stay above the value at the start of the current turn. -/
theorem neg_five_lower (q : Nat) : ∀ {x y : Nat} (s : Nat), s < 3 → 0 < y →
    x + 5 = 8 ^ (q + 1) * y → 9 ^ q * (8 * y) ≤ orbit (3 * q + s) x + 5 := by
  induction q with
  | zero =>
    intro x y s hs _ h
    have h2 : x + 5 = 8 * y := by simpa using h
    obtain ⟨h1, h3, _, _⟩ := neg_five_turn h2
    have a1 := T_ge_odd h1
    have a2 := T_ge_odd h3
    have : x ≤ orbit (3 * 0 + s) x := by
      match s, hs with
      | 0, _ => exact Nat.le_refl _
      | 1, _ => exact a1
      | 2, _ => exact Nat.le_trans a1 a2
    simp only [Nat.pow_zero, Nat.one_mul]; omega
  | succ q ih =>
    intro x y s hs hy h
    have h2 : x + 5 = 8 * (8 ^ (q + 1) * y) := by rw [h, Nat.pow_succ 8 (q + 1)]; ac_rfl
    have hT : T (T (T x)) + 5 = 8 ^ (q + 1) * (9 * y) := by
      rw [(neg_five_turn h2).2.2.2]; ac_rfl
    have := ih s hs (by omega : 0 < 9 * y) hT
    have e : 3 * (q + 1) + s = (3 * q + s) + 3 := by omega
    rw [e, orbit_add]
    show _ ≤ orbit (3 * q + s) (T (T (T x))) + 5
    have e2 : 9 ^ (q + 1) * (8 * y) = 9 ^ q * (8 * (9 * y)) := by rw [Nat.pow_succ]; ac_rfl
    rw [e2]; exact this

theorem bernoulli : ∀ k : Nat, 8 * 9 ^ k ≥ 8 * 8 ^ k + k * 8 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.add_mul k 1]
    have : k * (8 ^ k * 8) = 8 * (k * 8 ^ k) := by ac_rfl
    rw [this]; omega

/-- **Bounded gauges fail for every bounded window rule.** Let `g` be any function with values in
`{1, ..., B}` (it may read all of `n`) and let `W` bound the window lengths. Some positive `n`
has `n * g n < T^j n * g (T^j n)` for every `1 ≤ j ≤ W`: no choice of window, including one
that depends on `n`, makes the potential fail to rise there. -/
theorem bounded_gauge_fails (g : Nat → Nat) (B W : Nat) (h1 : ∀ x, 1 ≤ g x) (hB : ∀ x, g x ≤ B) :
    ∃ n, 0 < n ∧ ∀ j, 1 ≤ j → j ≤ W → n * g n < orbit j n * g (orbit j n) := by
  apply Classical.byContradiction
  intro hno
  have hstep : ∀ n, 0 < n → ∃ j, 1 ≤ j ∧ j ≤ W ∧ orbit j n * g (orbit j n) ≤ n * g n := by
    intro n hn
    apply Classical.byContradiction
    intro hc
    refine hno ⟨n, hn, fun j a b => ?_⟩
    apply Nat.lt_of_not_le
    intro hle
    exact hc ⟨j, a, b, hle⟩
  have hpos : ∀ i n, 0 < n → 0 < orbit i n := by
    intro i
    induction i with
    | zero => intro n h; exact h
    | succ i ih =>
      intro n h
      refine ih (T n) ?_
      by_cases ho : n % 2 = 1
      · rw [T_odd ho]; omega
      · rw [T_even (by omega)]; omega
  -- follow windows up to any time `t`
  have hreach : ∀ n, 0 < n → ∀ t, ∃ i, t ≤ i ∧ i ≤ t + W ∧
      orbit i n * g (orbit i n) ≤ n * g n := by
    intro n hn t
    induction t with
    | zero => exact ⟨0, Nat.le_refl _, by omega, Nat.le_refl _⟩
    | succ t ih =>
      obtain ⟨i, a, b, c⟩ := ih
      by_cases hi : t + 1 ≤ i
      · exact ⟨i, hi, by omega, c⟩
      · obtain ⟨j, j1, j2, j3⟩ := hstep (orbit i n) (hpos i n hn)
        refine ⟨j + i, by omega, by omega, ?_⟩
        rw [orbit_add]; exact Nat.le_trans j3 c
  -- the starting point: `q` turns to beat `B`, then `W + 1` turns of slack
  let q := 8 * (8 ^ (W + 2) * B)
  let m := q + (W + 1) + 1
  have hP : 0 < 8 ^ m := Nat.pow_pos (by decide)
  have h8 : 8 ≤ 8 ^ m := by
    show 8 ≤ 8 ^ (q + (W + 1) + 1)
    rw [Nat.pow_succ]; have := Nat.pow_pos (n := q + (W + 1)) (by decide : 0 < 8); omega
  obtain ⟨n, hn⟩ : ∃ n, n + 5 = 8 ^ m := ⟨8 ^ m - 5, by omega⟩
  obtain ⟨i, i1, i2, i3⟩ := hreach n (by omega) (3 * q)
  -- `i` lies in turn `p` with `q ≤ p`, inside the shadow
  have hp : q ≤ i / 3 := by omega
  have hpm : i / 3 + 1 ≤ m := by show i / 3 + 1 ≤ q + (W + 1) + 1; omega
  obtain ⟨z, hz⟩ : ∃ z, m = (i / 3 + 1) + z := ⟨m - (i / 3 + 1), by omega⟩
  have hx : n + 5 = 8 ^ (i / 3 + 1) * 8 ^ z := by rw [hn, hz, Nat.pow_add]
  have hlow := neg_five_lower (i / 3) (i % 3) (Nat.mod_lt _ (by decide)) (Nat.pow_pos (by decide)) hx
  rw [Nat.div_add_mod] at hlow
  have h9 : 9 ^ q ≤ 9 ^ (i / 3) := Nat.pow_le_pow_right (by decide) hp
  have hz1 : 1 ≤ 8 ^ z := Nat.pow_pos (by decide)
  have hlow2 : 8 * 9 ^ q ≤ orbit i n + 5 := by
    refine Nat.le_trans ?_ hlow
    have := Nat.mul_le_mul h9 (Nat.mul_le_mul_left 8 hz1)
    omega
  have hb := bernoulli q
  have hup : orbit i n ≤ n * B := by
    refine Nat.le_trans (Nat.le_mul_of_pos_right _ (h1 _)) (Nat.le_trans i3 ?_)
    exact Nat.mul_le_mul_left n (hB n)
  have e1 : 8 ^ m = 8 ^ q * 8 ^ (W + 2) := by
    rw [← Nat.pow_add]
    exact congrArg (8 ^ ·) (by omega : m = q + (W + 2))
  have hq : q * 8 ^ q = 8 * (8 ^ m * B) := by
    show 8 * (8 ^ (W + 2) * B) * 8 ^ q = _
    rw [e1]; ac_rfl
  have hnB : n * B ≤ 8 ^ m * B := Nat.mul_le_mul_right B (by omega)
  have h8q : 1 ≤ 8 ^ q := Nat.pow_pos (by decide)
  omega

/-! ### The quotient graph and the excursion program -/

section
variable {K : Type} [LE K] [LT K] [DecidableLT K] [Lean.Grind.IntModule K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

/-- Weighted edge that the step out of `n` leaves on residues mod `2^k`. -/
def edge (k : Nat) (r d : K) (n : Nat) : Edge Nat K :=
  ⟨n % 2 ^ k, if n % 2 = 1 then -r else d, T n % 2 ^ k⟩

/-- Quotient edges: those left by some positive integer. -/
def Step (k : Nat) (r d : K) (e : Edge Nat K) : Prop := ∃ n, 0 < n ∧ e = edge k r d n

/-- Quotient edges along the first `m` steps of an orbit. -/
def path (k : Nat) (r d : K) : Nat → Nat → List (Edge Nat K)
  | 0, _ => []
  | m + 1, n => edge k r d n :: path k r d m (T n)

omit [LE K] [LT K] [DecidableLT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K] in
theorem T_pos {n : Nat} (h : 0 < n) : 0 < T n := by
  by_cases ho : n % 2 = 1
  · rw [T_odd ho]; omega
  · rw [T_even (by omega)]; omega

omit [LE K] [LT K] [DecidableLT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K] in
theorem path_isWalk (k : Nat) (r d : K) (m : Nat) : ∀ {n : Nat}, 0 < n →
    IsWalk (Step k r d) (n % 2 ^ k) (path k r d m n) (orbit m n % 2 ^ k) := by
  induction m with
  | zero => intro n _; rfl
  | succ m ih => intro n hn; exact ⟨⟨n, hn, rfl⟩, rfl, ih (T_pos hn)⟩

omit [LE K] [LT K] [DecidableLT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K] in
theorem path_length (k : Nat) (r d : K) (m : Nat) : ∀ n, (path k r d m n).length = m := by
  induction m with
  | zero => intro n; rfl
  | succ m ih => intro n; simp [path, ih]

omit [LE K] [DecidableLT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K] in
theorem path_neg (k : Nat) {r : K} (d : K) (hr : -r < 0) (m : Nat) : ∀ {n : Nat},
    (∀ i, i < m → orbit i n % 2 = 1) → ∀ e ∈ path k r d m n, e.wt < 0 := by
  induction m with
  | zero => intro n _ e he; cases he
  | succ m ih =>
    intro n h e he
    rcases List.mem_cons.mp he with he | he
    · have h0 : n % 2 = 1 := h 0 (by omega)
      rw [he]; simpa [edge, h0] using hr
    · exact ih (fun i hi => h (i + 1) (by omega)) e he

omit [DecidableLT K] in
/-- **Coverage fails at `-1` for every finite cap.** For `m > L` the orbit of `2^m - 1` is a
walk of the quotient graph that the `L`-step theorem does not cover. -/
theorem ones_run_not_covered (k L m : Nat) {r d : K} (hr : 0 < r) (hm : L < m) :
    ¬ ExcursionBounded L (path k r d m (2 ^ m - 1)) := by
  intro h
  have hp : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have hx : (2 ^ m - 1) + 1 = 2 ^ m * 1 := by omega
  have hneg := path_neg k d (r := r) (by grind) m (ones_run m hx).1
  have := h [] _ [] (by simp) hneg
  rw [path_length] at this
  omega

omit [LE K] [LT K] [DecidableLT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K] in
/-- The self-loop at `-1 mod 2^k`, left by `n = 2 * 2^k - 1`. -/
theorem neg_one_loop (k : Nat) (r d : K) :
    ∃ e, Step k r d e ∧ e.src = 2 ^ k - 1 ∧ e.dst = 2 ^ k - 1 ∧ e.wt = -r := by
  have hM : 0 < 2 ^ k := Nat.pow_pos (by decide)
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = 2 * 2 ^ k := ⟨2 * 2 ^ k - 1, by omega⟩
  have ho : n % 2 = 1 := by omega
  have e1 : T n = (3 * n + 1) / 2 := T_odd ho
  have a1 : n = (2 ^ k - 1) + 2 ^ k := by omega
  have a2 : T n = (2 ^ k - 1) + 2 ^ k + 2 ^ k := by omega
  have hlt : 2 ^ k - 1 < 2 ^ k := by omega
  refine ⟨edge k r d n, ⟨n, by omega, rfl⟩, ?_, ?_, ?_⟩
  · show n % 2 ^ k = _
    rw [a1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · show T n % 2 ^ k = _
    rw [a2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · simp [edge, ho]

omit [DecidableLT K] in
/-- **Uncapped program (`L = ∞`).** No potential exists on any quotient mod `2^k`; the
negative cycle is the single loop at `-1`. -/
theorem uncapped_infeasible (k : Nat) {r d : K} (hr : 0 < r) :
    ¬ ∃ φ : Nat → K, IsPotential (Step k r d) φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨e, he, h1, h2, h3⟩ := neg_one_loop k r d
  have := hφ e he
  rw [h1, h2, h3] at this
  grind

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
set_option linter.unusedSectionVars false in
/-- **The `-1` loop lives only at `L = ∞`.** A closed walk made of odd steps alone is not a
refuting cycle for any finite cap. -/
theorem odd_cycle_never_refutes (L : Nat) {E : Edge Nat K → Prop} {u : Nat}
    {c : List (Edge Nat K)} (hc : ∀ e ∈ c, e.wt < 0) : ¬ RefutingCycle L E u c := by
  rintro ⟨_, h2, _, h4⟩
  obtain ⟨e, he, hn⟩ := exists_nonneg_of_bounded_reps h2 h4
  exact hn (hc e he)

/-- **The `-5` cycle refutes every cap `L ≥ 2`.** It has three edges, for every `k`. -/
theorem neg_five_refutes (k : Nat) {L : Nat} (hL : 2 ≤ L) {r d : K} (hr : 0 < r) (hd : 0 < d)
    (h : d < r + r) :
    ∃ u c, RefutingCycle L (Step k r d) u c ∧ c.length = 3 ∧ 3 ≤ (L + 1) * 2 ^ k := by
  have hM : 0 < 2 ^ k := Nat.pow_pos (by decide)
  obtain ⟨n, hn⟩ : ∃ n, n + 5 = 8 * 2 ^ k := ⟨8 * 2 ^ k - 5, by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := neg_five_turn hn
  have hsum : T (T (T n)) = n + 2 ^ k := by omega
  have hcl : orbit 3 n % 2 ^ k = n % 2 ^ k := by
    show T (T (T n)) % 2 ^ k = _
    rw [hsum, Nat.add_mod_right]
  have hw := path_isWalk k r d 3 (n := n) (by omega)
  rw [hcl] at hw
  have w1 : (edge k r d n).wt = -r := by simp [edge, h1]
  have w2 : (edge k r d (T n)).wt = -r := by simp [edge, h2]
  have w3 : (edge k r d (T (T n))).wt = d := by simp [edge, h3]
  have n1 : -r < 0 := by grind
  have n3 : ¬ d < 0 := by grind
  have hrun : RunOK L 0 (path k r d 3 n) 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [w1, w2, w3, bump, n1, n3, ite_true, ite_false]
    · omega
    · omega
    · omega
    · rfl
  refine ⟨n % 2 ^ k, path k r d 3 n, ⟨hw, by simp [path], ?_, ?_⟩, path_length k r d 3 n, ?_⟩
  · simp only [path, weight, w1, w2, w3]; grind
  · intro j
    have : RunOK L 0 (rep j (path k r d 3 n)) 0 := by
      induction j with
      | zero => rfl
      | succ j ih => exact runOK_append hrun ih
    exact bounded_of_runOK (Nat.zero_le _) this
  · exact Nat.le_trans (by omega : 3 ≤ (L + 1) * 1) (Nat.mul_le_mul_left _ hM)

/-- **The cap `L = 1` is feasible**, with the potential `0` after an even step and `-r` after
an odd one. The residue is not used. -/
theorem cap_one_feasible (k : Nat) {r d : K} (hr : 0 < r) (hrd : r ≤ d) :
    IsExcursionPotential 1 (Step k r d) (fun x => if x.2 = 0 then 0 else -r) := by
  rintro ⟨⟨a, i⟩, w, ⟨b, j⟩⟩ ⟨⟨n, _, he⟩, hi, hj, hb⟩
  simp only at hi hj hb
  have hw : w = if n % 2 = 1 then -r else d := congrArg Edge.wt he
  show (if j = 0 then (0 : K) else -r) ≤ (if i = 0 then 0 else -r) + w
  have n1 : -r < 0 := by grind
  have n3 : ¬ d < 0 := by grind
  by_cases ho : n % 2 = 1
  · rw [ite_eq_left ho] at hw
    subst hw
    simp only [bump, n1, ite_true] at hb
    have hi0 : i = 0 := by omega
    have hj1 : j ≠ 0 := by omega
    rw [ite_eq_right hj1, ite_eq_left hi0]; grind
  · rw [ite_eq_right ho] at hw
    subst hw
    simp only [bump, n3, ite_false] at hb
    rw [ite_eq_left hb]
    by_cases hi0 : i = 0
    · rw [ite_eq_left hi0]; grind
    · rw [ite_eq_right hi0]; grind

/-- **Sharp threshold.** On every quotient mod `2^k` the `L`-step program for the 3x+1 map has
a solution exactly when `L ≤ 1`. -/
theorem feasible_iff_cap_le_one (k L : Nat) {r d : K} (hr : 0 < r) (hrd : r ≤ d)
    (h : d < r + r) :
    (∃ φ : Nat × Nat → K, IsExcursionPotential L (Step k r d) φ) ↔ L ≤ 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    apply Classical.byContradiction
    intro hL
    obtain ⟨u, c, hc, _⟩ := neg_five_refutes k (L := L) (by omega) hr (by grind) h
    exact not_refutingCycle_of_potential hφ u c hc
  · intro hL
    exact ⟨_, excursionPotential_antitone hL (cap_one_feasible k hr hrd)⟩

end

/-- The hypotheses on `r = log (3/2)` and `d = log 2`, as integer facts. -/
theorem weight_facts : 3 ≤ 2 ^ 2 ∧ 2 ^ 3 < 3 ^ 2 := by decide

/-- An integer instance: weights `-4, 7` (in units of `log 2 / 7`, using `2^11 < 3^7`). -/
example (k L : Nat) :
    (∃ φ : Nat × Nat → Int, IsExcursionPotential L (Step k (4 : Int) 7) φ) ↔ L ≤ 1 :=
  feasible_iff_cap_le_one k L (by decide) (by decide) (by decide)

end ExcursionDeficit.Collatz

#print axioms ExcursionDeficit.Collatz.feasible_iff_cap_le_one
#print axioms ExcursionDeficit.Collatz.neg_five_refutes
#print axioms ExcursionDeficit.Collatz.uncapped_infeasible
#print axioms ExcursionDeficit.Collatz.odd_cycle_never_refutes
#print axioms ExcursionDeficit.Collatz.ones_run_not_covered
#print axioms ExcursionDeficit.Collatz.gauge_fails
#print axioms ExcursionDeficit.Collatz.neg_five_growth
#print axioms ExcursionDeficit.Collatz.isolated_odd_reaches_one
#print axioms ExcursionDeficit.Collatz.bounded_gauge_fails
#print axioms ExcursionDeficit.Collatz.cap_one_feasible
