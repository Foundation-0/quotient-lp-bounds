import GrandBraid.SharpBound
import GrandBraid.Realize

/-!
# How often the orientation of a mixture can change

The orientation of a cycle is the sign of the forward product minus the backward product. Two
kernels on a cycle of length `k` allow at most `k - 2` changes over positive parameters, and
`k - 2` is attained for every `k ≥ 3`. Three kernels on a triangle allow at most three changes on
an affine path of weights and six on a quadratic path. Both are attained.
-/

namespace GrandBraid

/-- `f` changes sign at least `n` times along increasing samples where `D` is positive. -/
def HasFlips (D f : Rat → Rat) (n : Nat) : Prop := ∃ t, Alternates D f t n

/-- `n` is the exact maximum number of sign changes. -/
def FlipsExactly (D f : Rat → Rat) (n : Nat) : Prop :=
  HasFlips D f n ∧ ∀ m, HasFlips D f m → m ≤ n

/-- The oriented difference of two kernels at mixing parameter `t`. -/
def oriented (X Y : List Rat) (t : Rat) : Rat := linProd X t - linProd Y t

/-- Two kernels on a cycle of length `k ≥ 2` change orientation at most `k - 2` times. -/
theorem oriented_flips_le (X Y : List Rat) (hlen : X.length = Y.length) (hprod : prod X = prod Y)
    (h2 : 2 ≤ X.length) {n : Nat} (h : HasFlips id (oriented X Y) n) : n + 2 ≤ X.length := by
  obtain ⟨t, ht⟩ := h
  rcases Nat.eq_zero_or_pos n with k | k
  · omega
  · exact flips_le X Y hlen hprod ht k

/-- An unbalanced pair is balanced at no more than `k - 2` positive parameters. -/
theorem cofinite_obstruction (X Y : List Rat) (hX : ∀ x ∈ X, 0 < x) (hY : ∀ y ∈ Y, 0 < y)
    (hlen : X.length = Y.length) (hprod : prod X = prod Y) (hne : ¬ X.Perm Y) (ts : List Rat)
    (hd : ts.Nodup) (hpos : ∀ t ∈ ts, 0 < t) (hz : ∀ t ∈ ts, linProd X t = linProd Y t) :
    ts.length + 2 ≤ X.length := by
  refine Nat.le_of_not_lt fun h => hne ?_
  exact (linProd_all_iff_perm X Y hX hY).mp fun t _ =>
    tests_suffice X Y hlen hprod ts (by omega) hd (fun t ht => by have := hpos t ht; grind) hz t

/-- Reads samples from a list. -/
def pick (l : List Rat) (i : Nat) : Rat := l.getD i 0

/-! ## Three edges -/

/-- The triangle `(0, 3, 3)`, `(1, 1, 4)` at base two. The ratio passes through one between the
shifts `-3` and `-1`, and it stays away from one at `-4` and `0`, where the max-plus discrepancy
has already vanished. -/
theorem triangle_lift :
    let R := fun l : Int => lift 2 ([0, 3, 3].map (l + ·)) / lift 2 ([1, 1, 4].map (l + ·))
    R (-3) = 24 / 25 ∧ R (-2) = 1 ∧ R (-1) = 25 / 24 ∧ R (-4) = 17 / 18 ∧ R 0 = 18 / 17 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- One change is the exact maximum for this triangle. -/
theorem triangle_exactly_one : FlipsExactly id (oriented [1, 8, 8] [2, 2, 16]) 1 := by
  refine ⟨⟨pick [1 / 8, 1 / 2], ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩,
    fun m h => ?_⟩
  have := oriented_flips_le [1, 8, 8] [2, 2, 16] rfl
    (by decide +kernel) (by decide) h
  simp at this; omega

/-- Balanced only at the parameter `1/4`, so the ordinary obstruction misses one point. -/
theorem triangle_dense (t : Rat) (ht : 0 < t) :
    oriented [1, 8, 8] [2, 2, 16] t = 0 ↔ t = 1 / 4 := by
  have e : oriented [1, 8, 8] [2, 2, 16] t = 12 * t * (t - 1 / 4) := by
    simp only [oriented, linProd, List.map_cons, List.map_nil, prod_cons, prod_nil]; grind
  rw [e]
  constructor
  · intro h
    rcases Rat.mul_eq_zero.mp h with h | h
    · grind
    · grind
  · intro h; rw [h]; grind

/-! ## Four and five edges with rational zeros -/

/-- Four edges with zeros exactly at `1/2` and `2`. -/
theorem square_factor (t : Rat) :
    oriented [3 / 2, 4, 2 / 3, 1 / 4] [5 / 2, 3, 2 / 5, 1 / 3] t =
      11 / 60 * t * (t - 1 / 2) * (t - 2) := by
  simp only [oriented, linProd, List.map_cons, List.map_nil, prod_cons, prod_nil]; grind

/-- The square changes orientation `+ → - → +`, and two is its exact maximum. -/
theorem square_exactly_two :
    FlipsExactly id (oriented [3 / 2, 4, 2 / 3, 1 / 4] [5 / 2, 3, 2 / 5, 1 / 3]) 2 := by
  refine ⟨⟨pick [1 / 4, 1, 3], ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩,
    fun m h => ?_⟩
  have := oriented_flips_le [3 / 2, 4, 2 / 3, 1 / 4] [5 / 2, 3, 2 / 5, 1 / 3] rfl
    (by decide +kernel) (by decide) h
  simp at this; omega

/-- Two positive tests do not settle a square: this pair passes at `1/2` and `2` and fails at
`1`. By `tests_suffice`, three tests always do. -/
theorem two_tests_insufficient :
    let X : List Rat := [3 / 2, 4, 2 / 3, 1 / 4]
    let Y : List Rat := [5 / 2, 3, 2 / 5, 1 / 3]
    linProd X (1 / 2) = linProd Y (1 / 2) ∧ linProd X 2 = linProd Y 2 ∧
      linProd X 1 ≠ linProd Y 1 ∧ prod X = prod Y := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- An integer square in max-plus terms, with the same two changes. -/
theorem tropical_square :
    ((List.range 9).map fun n : Nat => gap [0, 3, 3, 8] [1, 1, 6, 6] ((n : Rat) - 8)) =
      [0, 1, 2, 1, 0, -1, 0, 1, 0] := by decide +kernel

/-- Five edges with zeros exactly at `1/2`, `1` and `2`. -/
theorem pentagon_factor (t : Rat) :
    oriented [4 / 3, 5 / 3, 9 / 2, 2 / 5, 1 / 4] [5 / 2, 4, 3 / 4, 3 / 5, 2 / 9] t =
      -7 / 90 * t * (t - 1 / 2) * (t - 1) * (t - 2) := by
  simp only [oriented, linProd, List.map_cons, List.map_nil, prod_cons, prod_nil]; grind

/-- The pentagon changes orientation three times, and three is its exact maximum. -/
theorem pentagon_exactly_three :
    FlipsExactly id
      (oriented [4 / 3, 5 / 3, 9 / 2, 2 / 5, 1 / 4] [5 / 2, 4, 3 / 4, 3 / 5, 2 / 9]) 3 := by
  refine ⟨⟨pick [1 / 4, 3 / 4, 3 / 2, 3],
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩, fun m h => ?_⟩
  have := oriented_flips_le [4 / 3, 5 / 3, 9 / 2, 2 / 5, 1 / 4] [5 / 2, 4, 3 / 4, 3 / 5, 2 / 9] rfl
    (by decide +kernel) (by decide) h
  simp at this; omega

/-- An integer pentagon at base three with the same pattern. -/
theorem pentagon_base_three :
    let R := fun l : Int => lift 3 ([0, 3, 3, 7, 7].map (l + ·)) /
      lift 3 ([1, 1, 5, 5, 8].map (l + ·))
    R (-7) = 2758521 / 3330625 ∧ R (-5) = 38125 / 35301 ∧ R (-3) = 35301 / 38125 ∧
      R (-1) = 3330625 / 2758521 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Every length -/

/-- Sum of `max 0 (a - z)` over an integer list. -/
def above (l : List Int) (z : Int) : Int := posSum (l.map (· - z))

/-- Interior and right-end knots of the alternating family, split by sign. The full lists are
`0 :: up` and `down`. -/
def knots : Nat → List Int × List Int
  | 0 => ([2], [1, 1])
  | j + 1 => ((knots j).2.map (· + 2), 1 :: 1 :: (knots j).1.map (· + 2))

theorem above_shift (l : List Int) (z : Int) : above (l.map (· + 2)) (z + 2) = above l z := by
  unfold above; rw [List.map_map]
  congr 2
  exact List.map_congr_left fun a _ => by simp only [Function.comp]; omega

theorem isum_shift (l : List Int) : isum (l.map (· + 2)) = isum l + 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, isum, ih, List.length_cons]; omega

theorem knots_facts (j : Nat) : (knots j).1.length = j + 1 ∧ (knots j).2.length = j + 2 ∧
    isum (knots j).1 = isum (knots j).2 ∧ (∀ a ∈ (knots j).1, 1 ≤ a) ∧ ∀ a ∈ (knots j).2, 1 ≤ a := by
  induction j with
  | zero => refine ⟨rfl, rfl, rfl, by simp [knots], by simp [knots]⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨by simp [knots, h2], by simp [knots, h1], ?_, ?_, ?_⟩
    · simp only [knots, isum, isum_shift, h1, h2, h3]; omega
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have := h5 b hb; omega
    · intro a ha
      simp only [knots, List.mem_cons] at ha
      rcases ha with e | e | e
      · omega
      · omega
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp e
        have := h4 b hb; omega

theorem above_low (l : List Int) (z : Int) (h : ∀ a ∈ l, z ≤ a) :
    above l z = isum l - z * l.length := by
  induction l with
  | nil => simp [above, posSum, isum]
  | cons a l ih =>
    have i := ih fun b hb => h b (by simp [hb])
    have ha := h a (by simp)
    unfold above at *
    simp only [List.map_cons, posSum, isum, List.length_cons]
    have e : ((a - z).toNat : Int) = a - z := Int.toNat_of_nonneg (by omega)
    have e2 : z * ((l.length + 1 : Nat) : Int) = z * l.length + z := by
      rw [Int.natCast_add, Int.mul_add]; simp
    rw [e2]; simp only [Int.natCast_add, e]; omega

/-- The sign `(-1) ^ i`. -/
def alt : Nat → Int
  | 0 => 1
  | i + 1 => -alt i

/-- At the odd knots `1, 3, ..., 2 j + 1` the discrepancy alternates between `1` and `-1`. -/
theorem knots_alternate (j i : Nat) (h : i ≤ j) :
    above (knots j).1 (2 * i + 1) - above (knots j).2 (2 * i + 1) = alt i := by
  have step : ∀ j (z : Int), -1 ≤ z → above (knots (j + 1)).1 (z + 2) -
      above (knots (j + 1)).2 (z + 2) = -(above (knots j).1 z - above (knots j).2 z) := by
    intro j z hz
    have e : above (knots (j + 1)).2 (z + 2) =
        ((1 - (z + 2)).toNat : Int) + ((1 - (z + 2)).toNat : Int) + above (knots j).1 z := by
      rw [← above_shift (knots j).1 z]; unfold above
      simp only [knots, List.map_cons, posSum, Int.natCast_add]; omega
    have e0 : (1 - (z + 2)).toNat = 0 := by omega
    rw [e, e0, show (knots (j + 1)).1 = (knots j).2.map (· + 2) from rfl, above_shift]; omega
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => decide
    | succ j =>
      have := step j (-1) (by omega)
      obtain ⟨h1, h2, h3, h4, h5⟩ := knots_facts j
      rw [above_low (knots j).1 (-1) fun a ha => by have := h4 a ha; omega,
        above_low (knots j).2 (-1) fun a ha => by have := h5 a ha; omega, h1, h2, h3] at this
      show above (knots (j + 1)).1 (-1 + 2) - above (knots (j + 1)).2 (-1 + 2) = 1
      rw [this]; omega
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have := step j (2 * i + 1) (by omega)
      rw [ih j (by omega)] at this
      have e : (2 * ((i + 1 : Nat) : Int) + 1) = 2 * (i : Int) + 1 + 2 := by omega
      rw [e, this]; rfl

/-- The product `linProd` of powers, at a power, is a shifted lift. -/
theorem linProd_zpow {q : Rat} (hq : 1 < q) (l : List Int) (z : Int) :
    linProd (l.map (q ^ ·)) (q ^ (-z)) = lift q (l.map (· - z)) := by
  unfold linProd lift
  rw [List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp]
  rw [← zpow_add hq]; congr 2; omega

/-- **Alternating family.** For every length `j + 2` and every base with `q + 1 ≥ 2 ^ (j + 1)`,
integer lists exist whose ordinary difference changes sign `j` times over positive parameters. -/
theorem alternating_family {q : Rat} (hq : 1 < q) (j : Nat) (hT : 2 ^ (j + 1) ≤ q + 1) :
    ∃ x y : List Int, x.length = j + 2 ∧ y.length = j + 2 ∧ isum x = isum y ∧
      HasFlips id (oriented (x.map (q ^ ·)) (y.map (q ^ ·))) j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := knots_facts j
  let x := 0 :: (knots j).1
  let y := (knots j).2
  let z : Nat → Int := fun i => 2 * ((j - i : Nat) : Int) + 1
  -- the value at each sample has the sign of `alt`
  have val : ∀ i, i ≤ j →
      (alt (j - i) = 1 → 0 < oriented (x.map (q ^ ·)) (y.map (q ^ ·)) (q ^ (-z i))) ∧
      (alt (j - i) = -1 → oriented (x.map (q ^ ·)) (y.map (q ^ ·)) (q ^ (-z i)) < 0) := by
    intro i hi
    have a := knots_alternate j (j - i) (by omega)
    have zp : 1 ≤ z i := by simp only [z]; omega
    have px : (posSum (x.map (· - z i)) : Int) = above (knots j).1 (z i) := by
      unfold above; simp only [x, List.map_cons, posSum]
      have : (0 - z i).toNat = 0 := by omega
      rw [this]; omega
    have g : igap (x.map (· - z i)) (y.map (· - z i)) = alt (j - i) := by
      unfold igap; rw [px]; exact a
    have g' : igap (y.map (· - z i)) (x.map (· - z i)) = -alt (j - i) := by
      rw [← g]; unfold igap; omega
    have shift : ∀ l : List Int, isum (l.map (· - z i)) = isum l - l.length * z i := by
      intro l
      induction l with
      | nil => simp [isum]
      | cons a l ih =>
        simp only [List.map_cons, isum, ih, List.length_cons, Int.natCast_add, Int.add_mul]
        omega
    have lx : x.length = j + 2 := by simp [x, h1]
    have ly : y.length = j + 2 := h2
    have s : isum (x.map (· - z i)) = isum (y.map (· - z i)) := by
      rw [shift, shift, lx, ly]
      have : isum x = isum y := by simp only [x, y, isum, h3]; omega
      rw [this]
    have T : (2 : Rat) ^ (j + 2) ≤ 2 * (q ^ 1 + 1) := by
      rw [Rat.pow_succ, Rat.pow_one]; grind
    unfold oriented
    rw [linProd_zpow hq, linProd_zpow hq]
    constructor
    · intro e
      have := sign_of_pow_ge hq (x.map (· - z i)) (y.map (· - z i)) (by simp [lx, ly]) s 1
        (by omega) (by rw [g, e]; rfl) (by simpa [lx] using T)
      grind
    · intro e
      have := sign_of_pow_ge hq (y.map (· - z i)) (x.map (· - z i)) (by simp [lx, ly]) s.symm 1
        (by omega) (by rw [g', e]; rfl) (by simpa [ly] using T)
      grind
  have altv : ∀ i, alt i = 1 ∨ alt i = -1 := by
    intro i; induction i with
    | zero => exact Or.inl rfl
    | succ i ih => simp only [alt]; omega
  refine ⟨x, y, by simp [x, h1], h2, by simp only [x, y, isum, h3]; omega,
    fun i => q ^ (-z i), fun i _ => zpow_pos hq _, fun i hi => zpow_lt_zpow hq ?_, fun i hi => ?_⟩
  · simp only [z]; omega
  · have a := val i (by omega); have b := val (i + 1) (by omega)
    have e : alt (j - i) = -alt (j - (i + 1)) := by
      have : j - i = (j - (i + 1)) + 1 := by omega
      rw [this]; rfl
    rcases altv (j - (i + 1)) with k | k
    · have b1 := b.1 k
      have a1 := a.2 (by rw [e, k])
      have := Rat.mul_pos b1 (Rat.neg_lt_neg a1 |> fun h => (by simpa using h :
        0 < -oriented (x.map (q ^ ·)) (y.map (q ^ ·)) (q ^ (-z i))))
      grind
    · have b1 := b.2 k
      have a1 := a.1 (by rw [e, k]; rfl)
      have := Rat.mul_pos a1 (Rat.neg_lt_neg b1 |> fun h => (by simpa using h :
        0 < -oriented (x.map (q ^ ·)) (y.map (q ^ ·)) (q ^ (-z (i + 1)))))
      grind

theorem prod_zpow {q : Rat} (hq : 1 < q) (l : List Int) : prod (l.map (q ^ ·)) = q ^ isum l := by
  induction l with
  | nil => simp [isum, Rat.zpow_zero]
  | cons a l ih => simp only [List.map_cons, prod_cons, isum, ih, zpow_add hq]

/-- **Exact maximum for two kernels.** For every cycle length `k = j + 2 ≥ 3`, positive lists with
equal products change orientation at most `j = k - 2` times, and some pair reaches `j`. -/
theorem two_kernel_max_flips (j : Nat) (hj : 0 < j) :
    (∃ X Y : List Rat, X.length = j + 2 ∧ Y.length = j + 2 ∧ (∀ x ∈ X, 0 < x) ∧ (∀ y ∈ Y, 0 < y) ∧
      prod X = prod Y ∧ FlipsExactly id (oriented X Y) j) ∧
    ∀ X Y : List Rat, X.length = j + 2 → Y.length = j + 2 → prod X = prod Y →
      ∀ n, HasFlips id (oriented X Y) n → n ≤ j := by
  have upper : ∀ X Y : List Rat, X.length = j + 2 → Y.length = j + 2 → prod X = prod Y →
      ∀ n, HasFlips id (oriented X Y) n → n ≤ j := fun X Y hX hY hp n h => by
    have := oriented_flips_le X Y (hX.trans hY.symm) hp (by omega) h; omega
  refine ⟨?_, upper⟩
  have hq : (1 : Rat) < 2 ^ (j + 1) := by
    have := one_le_pow (q := 2) (by decide) j
    rw [Rat.pow_succ]; grind
  obtain ⟨x, y, h1, h2, h3, h4⟩ := alternating_family hq j (by grind)
  have pos' : ∀ l : List Int, ∀ a ∈ l.map (((2 : Rat) ^ (j + 1)) ^ ·), 0 < a := fun l a ha => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp ha; exact zpow_pos hq z
  have e : prod (x.map (((2 : Rat) ^ (j + 1)) ^ ·)) = prod (y.map (((2 : Rat) ^ (j + 1)) ^ ·)) := by
    rw [prod_zpow hq, prod_zpow hq, h3]
  exact ⟨_, _, by simp [h1], by simp [h2], pos' x, pos' y, e, h4,
    upper _ _ (by simp [h1]) (by simp [h2]) e⟩

/-- The same maximum with actual matrices: for every cycle length `m + 1 ≥ 3`, two strictly
positive stochastic matrices in detailed balance whose blends `P + t Q` change orientation exactly
`m - 1` times over `t > 0`. -/
theorem stochastic_max_flips (m : Nat) (hm : 2 ≤ m) :
    ∃ P Q : Mat (m + 1), (∀ i j, 0 < P i j) ∧ (∀ i j, 0 < Q i j) ∧ Stoch P ∧ Stoch Q ∧
      DB P ∧ DB Q ∧ FlipsExactly id (fun t =>
        (fprod fun i => P i (i + 1) + t * Q i (i + 1)) -
          fprod fun i => P (i + 1) i + t * Q (i + 1) i) (m - 1) := by
  obtain ⟨⟨X, Y, hX, hY, pX, pY, hp, hflip⟩, -⟩ := two_kernel_max_flips (m - 1) (by omega)
  have lX : X.length = m + 1 := by omega
  have lY : Y.length = m + 1 := by omega
  let f : Fin (m + 1) → Rat := fun i => X[i.val]
  let r : Fin (m + 1) → Rat := fun i => Y[i.val]
  have eX : List.ofFn f = X := List.ext_getElem (by simp only [List.length_ofFn, lX]) fun i h1 h2 => by
    rw [List.getElem_ofFn]
  have eY : List.ofFn r = Y := List.ext_getElem (by simp only [List.length_ofFn, lY]) fun i h1 h2 => by
    rw [List.getElem_ofFn]
  obtain ⟨H1, p1, h1⟩ := realize_cycle hm (fun _ => 1) (fun _ => 1) (fun _ => by decide)
    (fun _ => by decide) rfl
  obtain ⟨H2, p2, h2⟩ := realize_cycle hm f r (fun i => pX _ (List.getElem_mem _))
    (fun i => pY _ (List.getElem_mem _)) (by unfold fprod; rw [eX, eY]; exact hp)
  let H := H1 + H2
  have pH : 0 < H := by simp only [H]; grind
  obtain ⟨P, a1, a2, a3, a4, a5⟩ := h1 H (by simp only [H]; grind)
  obtain ⟨Q, b1, b2, b3, b4, b5⟩ := h2 H (by simp only [H]; grind)
  have scale : ∀ (g : Fin (m + 1) → Rat) (L : List Rat), List.ofFn g = L → ∀ t,
      (fprod fun i => 1 / H + t * (g i / H)) = fprod (fun _ : Fin (m + 1) => H⁻¹) * linProd L t := by
    intro g L hg t
    have e : linProd L t = fprod fun i => 1 + t * g i := by
      rw [← hg]; simp only [linProd, fprod, ofFn_eq_map, List.map_map, Function.comp_def]
    rw [e, ← fprod_mul]
    exact fprod_congr fun i => by rw [Rat.div_def, Rat.div_def]; grind
  have c : 0 < fprod (fun _ : Fin (m + 1) => H⁻¹) := fprod_pos fun _ => Rat.inv_pos.mpr pH
  have key : (fun t => (fprod fun i => P i (i + 1) + t * Q i (i + 1)) -
      fprod fun i => P (i + 1) i + t * Q (i + 1) i) =
      fun t => fprod (fun _ : Fin (m + 1) => H⁻¹) * oriented X Y t := funext fun t => by
    simp only [a4, a5, b4, b5]
    rw [scale f X eX, scale r Y eY]; unfold oriented; grind
  refine ⟨P, Q, a1, b1, a2, b2, a3, b3, ?_⟩
  rw [key]
  generalize fprod (fun _ : Fin (m + 1) => H⁻¹) = K at c
  have flipK : ∀ a b : Rat, K * a * (K * b) < 0 ↔ a * b < 0 := fun a b => by
    have e : K * a * (K * b) = (K * K) * (a * b) := by grind
    rw [e]; exact Rat.mul_neg_iff_of_pos_left (Rat.mul_pos c c)
  have same : ∀ n, HasFlips id (fun t => K * oriented X Y t) n ↔ HasFlips id (oriented X Y) n :=
    fun n => ⟨fun ⟨t, h⟩ => ⟨t, h.mem, h.lt, fun i hi => (flipK _ _).mp (h.flip i hi)⟩,
      fun ⟨t, h⟩ => ⟨t, h.mem, h.lt, fun i hi => (flipK _ _).mpr (h.flip i hi)⟩⟩
  exact ⟨(same _).mpr hflip.1, fun n h => hflip.2 n ((same n).mp h)⟩

/-! ## Paths of polynomial weights -/

/-- The product of polynomials with at most `e + 1` coefficients each. -/
theorem prod_poly (e : Nat) (E : List (List Rat)) (h : ∀ p ∈ E, p.length ≤ e + 1) :
    ∃ Q : List Rat, Q.length ≤ E.length * e + 1 ∧
      ∀ t, eval Q t = prod (E.map fun p => eval p t) := by
  induction E with
  | nil => exact ⟨[1], by simp, fun t => by simp; grind⟩
  | cons p E ih =>
    obtain ⟨Q, h1, h2⟩ := ih fun a ha => h a (by simp [ha])
    refine ⟨pmul p Q, ?_, fun t => by rw [eval_pmul, h2]; rfl⟩
    have := length_pmul_le (h p (by simp)) h1
    rw [List.length_cons, Nat.add_mul]; omega

/-- **Any number of kernels.** If every cycle entry is a polynomial of degree at most `e` in the
path parameter, a cycle of length `k` changes orientation at most `k e` times. -/
theorem path_flips_le (D : Rat → Rat) (e : Nat) (E F : List (List Rat))
    (hlen : E.length = F.length) (hE : ∀ p ∈ E, p.length ≤ e + 1) (hF : ∀ p ∈ F, p.length ≤ e + 1)
    {n : Nat}
    (h : HasFlips D (fun t => prod (E.map fun p => eval p t) - prod (F.map fun p => eval p t)) n) :
    n ≤ E.length * e := by
  obtain ⟨t, ht⟩ := h
  rcases Nat.eq_zero_or_pos n with k | k
  · omega
  obtain ⟨P, p1, p2⟩ := prod_poly e E hE
  obtain ⟨Q, q1, q2⟩ := prod_poly e F hF
  have e1 : (fun t => prod (E.map fun p => eval p t) - prod (F.map fun p => eval p t)) =
      eval (padd P (pscale (-1) Q)) := funext fun t => by
    rw [eval_padd, eval_pscale, p2, q2]; grind
  rw [e1] at ht
  have a := flips_lt_length _ ht k
  have b : (padd P (pscale (-1) Q)).length ≤ E.length * e + 1 :=
    length_padd_le p1 (by simpa [hlen] using q1)
  omega

/-! ## Three stochastic kernels on a triangle -/

/-- Forward list `(2, 4, 5)`, backward list `(10, 2, 2)`. -/
def kernelA : Mat 3 := rows 32 [[28, 2, 2], [10, 18, 4], [5, 2, 25]] 3

/-- Forward list `(10, 2, 2)`, backward list `(2, 4, 5)`. -/
def kernelB : Mat 3 := rows 32 [[17, 10, 5], [2, 28, 2], [2, 4, 26]] 3

/-- All off-diagonal entries equal. -/
def kernelC : Mat 3 := rows 32 [[30, 1, 1], [1, 30, 1], [1, 1, 30]] 3

theorem kernels_valid :
    (Stoch kernelA ∧ DB kernelA ∧ ∀ i j, 0 < kernelA i j) ∧
    (Stoch kernelB ∧ DB kernelB ∧ ∀ i j, 0 < kernelB i j) ∧
    (Stoch kernelC ∧ DB kernelC ∧ ∀ i j, 0 < kernelC i j) := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel⟩, ⟨fun i => [5, 1, 2][i], ?_, ?_⟩, ?_⟩,
    ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨fun i => [2, 10, 5][i], ?_, ?_⟩, ?_⟩,
    ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨fun _ => 1, ?_, ?_⟩, ?_⟩⟩ <;> decide +kernel

/-- Forward product minus backward product of the triangle. -/
def triangleGap (M : Mat 3) : Rat := M 0 1 * M 1 2 * M 2 0 - M 1 0 * M 2 1 * M 0 2

/-- The blend with weights `(1 - s) / 2`, `s / 2`, `1 / 2`. -/
def affineBlend (s : Rat) : Mat 3 := fun i j =>
  (1 - s) / 2 * kernelA i j + s / 2 * kernelB i j + 1 / 2 * kernelC i j

/-- The blend at `s = 4 u (1 - u)`, a quadratic path of weights in the simplex. -/
def quadraticBlend (u : Rat) : Mat 3 := affineBlend (4 * u * (1 - u))

theorem affine_factor (s : Rat) :
    triangleGap (affineBlend s) = 3 * (4 * s - 1) * (2 * s - 1) * (4 * s - 3) / 64 ^ 3 := by
  have a : kernelA 0 1 = 2 / 32 ∧ kernelA 1 2 = 4 / 32 ∧ kernelA 2 0 = 5 / 32 ∧
      kernelA 1 0 = 10 / 32 ∧ kernelA 2 1 = 2 / 32 ∧ kernelA 0 2 = 2 / 32 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have b : kernelB 0 1 = 10 / 32 ∧ kernelB 1 2 = 2 / 32 ∧ kernelB 2 0 = 2 / 32 ∧
      kernelB 1 0 = 2 / 32 ∧ kernelB 2 1 = 4 / 32 ∧ kernelB 0 2 = 5 / 32 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have c : kernelC 0 1 = 1 / 32 ∧ kernelC 1 2 = 1 / 32 ∧ kernelC 2 0 = 1 / 32 ∧
      kernelC 1 0 = 1 / 32 ∧ kernelC 2 1 = 1 / 32 ∧ kernelC 0 2 = 1 / 32 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
  simp only [triangleGap, affineBlend, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, c1, c2, c3,
    c4, c5, c6]
  grind

theorem triangle_affine_le (D f : Rat → Rat) (E F : List (List Rat)) (e n : Nat)
    (hE : E.length = 3) (hF : F.length = 3) (h1 : ∀ p ∈ E, p.length ≤ e + 1)
    (h2 : ∀ p ∈ F, p.length ≤ e + 1)
    (hf : ∀ t, f t = prod (E.map fun p => eval p t) - prod (F.map fun p => eval p t))
    (h : HasFlips D f n) : n ≤ 3 * e := by
  rw [funext hf] at h
  have := path_flips_le D e E F (hE.trans hF.symm) h1 h2 h
  rwa [hE] at this

/-- **Affine path, three kernels.** On `0 < s < 1` the orientation changes exactly three times. No
affine path of any number of kernels on a triangle does more (`path_flips_le`). -/
theorem affine_exactly_three :
    FlipsExactly (fun s => s * (1 - s)) (fun s => triangleGap (affineBlend s)) 3 := by
  refine ⟨⟨pick [1 / 8, 3 / 8, 5 / 8, 7 / 8],
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩, fun m h => ?_⟩
  refine triangle_affine_le _ _ [[-3, 12], [-1, 2], [-3 / 64 ^ 3, 4 / 64 ^ 3]] [[], [], []] 1 m
    rfl rfl (by simp) (by simp) (fun s => ?_) h
  simp only [affine_factor, List.map_cons, List.map_nil, prod_cons, prod_nil, eval_cons, eval_nil]
  grind

/-- **Quadratic path, three kernels.** On `0 < u < 1` the orientation changes exactly six times. No
quadratic path of any number of kernels on a triangle does more (`path_flips_le`). -/
theorem quadratic_exactly_six :
    FlipsExactly (fun u => u * (1 - u)) (fun u => triangleGap (quadraticBlend u)) 6 := by
  refine ⟨⟨pick [1 / 100, 1 / 10, 1 / 5, 1 / 2, 4 / 5, 9 / 10, 99 / 100],
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩, fun m h => ?_⟩
  refine triangle_affine_le _ _ [[-3, 48, -48], [-1, 8, -8],
    [-3 / 64 ^ 3, 16 / 64 ^ 3, -16 / 64 ^ 3]] [[], [], []] 2 m rfl rfl (by simp) (by simp)
    (fun u => ?_) h
  simp only [quadraticBlend, affine_factor, List.map_cons, List.map_nil, prod_cons, prod_nil,
    eval_cons, eval_nil]
  grind

/-- The weights stay in the simplex along both paths. -/
theorem weights_in_simplex (s : Rat) (h : 0 < s * (1 - s)) :
    0 < (1 - s) / 2 ∧ 0 < s / 2 ∧ (1 - s) / 2 + s / 2 + 1 / 2 = 1 := by
  have a : 0 < s := Rat.not_le.mp fun k => by
    have := Rat.mul_nonneg (show 0 ≤ -s by grind) (show 0 ≤ 1 - s by grind); grind
  have b : 0 < 1 - s := (Rat.mul_pos_iff_of_pos_left a).mp h
  refine ⟨by grind, by grind, by grind⟩

end GrandBraid
