import SimplexCurl.RowScaled

/-!
# Mixtures of kernels and weighted symmetry

A matrix is `Reversible` when some positive row weights make it symmetric.
`cycleGap` compares the two products around a triangle.
-/

namespace SimplexCurl

variable {n : Nat}

/-- Some positive row weights make `A` symmetric. -/
def Reversible (A : Mat n) : Prop :=
  ∃ w : Vec n, (∀ i, 0 < w i) ∧ ∀ i j, w i * A i j = w j * A j i

/-- The product around `i → j → k → i` minus the product the other way round. -/
def cycleGap (A : Mat n) (i j k : Fin n) : Rat :=
  A i j * A j k * A k i - A i k * A k j * A j i

theorem cycleGap_of_reversible (A : Mat n) (h : Reversible A) (i j k : Fin n) :
    cycleGap A i j k = 0 := by
  obtain ⟨w, hw, h⟩ := h
  have e1 := h i j; have e2 := h j k; have e3 := h k i
  have hne : w i * (w j * w k) ≠ 0 := by
    have := Rat.mul_pos (hw i) (Rat.mul_pos (hw j) (hw k)); grind
  have : w i * (w j * w k) * cycleGap A i j k = 0 := by
    have l : w i * (w j * w k) * (A i j * A j k * A k i) =
        (w i * A i j) * (w j * A j k) * (w k * A k i) := by grind
    have r : w i * (w j * w k) * (A i k * A k j * A j i) =
        (w j * A j i) * (w k * A k j) * (w i * A i k) := by grind
    have : w i * (w j * w k) * cycleGap A i j k =
        w i * (w j * w k) * (A i j * A j k * A k i) -
          w i * (w j * w k) * (A i k * A k j * A j i) := by unfold cycleGap; grind
    rw [this, l, r, e1, e2, e3]; grind
  rcases Rat.mul_eq_zero.mp this with h | h
  · exact absurd h hne
  · exact h

/-- Kolmogorov's test for positive matrices: triangles are enough. -/
theorem reversible_iff_cycleGap (A : Mat n) (hA : ∀ i j, 0 < A i j) :
    Reversible A ↔ ∀ i j k, cycleGap A i j k = 0 := by
  constructor
  · exact fun h i j k => cycleGap_of_reversible A h i j k
  · intro h
    match n, A, hA, h with
    | 0, _, _, _ => exact ⟨fun _ => 1, fun i => i.elim0, fun i => i.elim0⟩
    | _ + 1, A, hA, h =>
      refine ⟨fun i => A 0 i / A i 0, fun i => ?_, fun i j => ?_⟩
      · show 0 < A 0 i / A i 0
        rw [Rat.div_def]; exact Rat.mul_pos (hA 0 i) (Rat.inv_pos.mpr (hA i 0))
      · have h1 := h 0 i j
        have p := hA i 0; have q := hA j 0
        have p' : A i 0 ≠ 0 := by grind
        have q' : A j 0 ≠ 0 := by grind
        unfold cycleGap at h1
        show A 0 i / A i 0 * A i j = A 0 j / A j 0 * A j i
        grind

theorem scaleRows_isReversible (B : Mat n) (hB : IsSymm B) (d : Vec n) (hd : ∀ i, 0 < d i) :
    Reversible (scaleRows B d) :=
  ⟨d, hd, scaleRows_reversible B hB d fun i => by have := hd i; grind⟩

/-! ## The gap of a mixture -/

def mix (u : Rat) (A : Mat n) (v : Rat) (C : Mat n) : Mat n := fun i j => u * A i j + v * C i j

/-- The part of the gap with two factors from `A` and one from `C`. -/
def crossGap (A C : Mat n) (i j k : Fin n) : Rat :=
  (A i j * A j k * C k i + A i j * C j k * A k i + C i j * A j k * A k i) -
  (A i k * A k j * C j i + A i k * C k j * A j i + C i k * A k j * A j i)

theorem cycleGap_mix (u v : Rat) (A C : Mat n) (i j k : Fin n) :
    cycleGap (mix u A v C) i j k =
      u ^ 3 * cycleGap A i j k + u ^ 2 * v * crossGap A C i j k +
        u * v ^ 2 * crossGap C A i j k + v ^ 3 * cycleGap C i j k := by
  unfold cycleGap crossGap mix; grind

/-- When both parts are reversible, only the two mixed terms survive. -/
theorem cycleGap_mix_of_reversible (u v : Rat) (A C : Mat n) (hA : Reversible A)
    (hC : Reversible C) (i j k : Fin n) :
    cycleGap (mix u A v C) i j k = u * v * (u * crossGap A C i j k + v * crossGap C A i j k) := by
  rw [cycleGap_mix, cycleGap_of_reversible A hA, cycleGap_of_reversible C hC]; grind

/-- The mixed term in terms of kernels and weights. Each summand carries the
determinant `d i * e j - d j * e i` (written with inverses), so equal profiles kill it. -/
theorem crossGap_scaleRows (B C : Mat n) (hB : IsSymm B) (hC : IsSymm C) (d e : Vec n)
    (i j k : Fin n) :
    crossGap (scaleRows B d) (scaleRows C e) i j k =
      C i j * B j k * B k i * (1 / d k) * (1 / e i * (1 / d j) - 1 / e j * (1 / d i)) +
      B i j * C j k * B k i * (1 / d i) * (1 / e j * (1 / d k) - 1 / e k * (1 / d j)) +
      B i j * B j k * C k i * (1 / d j) * (1 / e k * (1 / d i) - 1 / e i * (1 / d k)) := by
  have h1 := hB i j; have h2 := hB j k; have h3 := hB k i
  have h4 := hC i j; have h5 := hC j k; have h6 := hC k i
  unfold crossGap scaleRows; simp only [Rat.div_def]; grind

/-- Testing two ratios is enough to know the gap for every ratio. -/
theorem crossGaps_zero_iff_two_ratios (A C : Mat n) (hA : Reversible A) (hC : Reversible C)
    (i j k : Fin n) :
    (cycleGap (mix 1 A 1 C) i j k = 0 ∧ cycleGap (mix 1 A 2 C) i j k = 0) ↔
      ∀ u v, cycleGap (mix u A v C) i j k = 0 := by
  simp only [cycleGap_mix_of_reversible _ _ A C hA hC]
  constructor
  · rintro ⟨h1, h2⟩ u v
    have a : crossGap A C i j k = 0 := by grind
    have b : crossGap C A i j k = 0 := by grind
    rw [a, b]; grind
  · exact fun h => ⟨h 1 1, h 1 2⟩

/-! ## Exactly when all mixtures stay reversible -/

/-- Two triples with equal sums, equal pair sums and equal products are permutations. -/
theorem triple_match (x1 x2 x3 y1 y2 y3 : Rat) (h1 : x1 + x2 + x3 = y1 + y2 + y3)
    (h2 : x1 * x2 + x2 * x3 + x3 * x1 = y1 * y2 + y2 * y3 + y3 * y1)
    (h3 : x1 * x2 * x3 = y1 * y2 * y3) :
    (x1 = y1 ∧ x2 = y2 ∧ x3 = y3) ∨ (x1 = y1 ∧ x2 = y3 ∧ x3 = y2) ∨
    (x1 = y2 ∧ x2 = y1 ∧ x3 = y3) ∨ (x1 = y2 ∧ x2 = y3 ∧ x3 = y1) ∨
    (x1 = y3 ∧ x2 = y1 ∧ x3 = y2) ∨ (x1 = y3 ∧ x2 = y2 ∧ x3 = y1) := by
  have pair : ∀ a b c d : Rat, a + b = c + d → a * b = c * d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := fun a b c d s p => by
    have : (a - c) * (a - d) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with h | h
    · left; constructor <;> grind
    · right; constructor <;> grind
  have f : (x1 - y1) * ((x1 - y2) * (x1 - y3)) = 0 := by grind
  have s2 : x2 * x3 = (y1 * y2 + y2 * y3 + y3 * y1) - x1 * (y1 + y2 + y3 - x1) := by grind
  rcases Rat.mul_eq_zero.mp f with h | h
  · have e : x1 = y1 := by grind
    subst e
    rcases pair x2 x3 y2 y3 (by grind) (by grind) with h | h <;> grind
  · rcases Rat.mul_eq_zero.mp h with h | h
    · have e : x1 = y2 := by grind
      subst e
      rcases pair x2 x3 y1 y3 (by grind) (by grind) with h | h <;> grind
    · have e : x1 = y3 := by grind
      subst e
      rcases pair x2 x3 y1 y2 (by grind) (by grind) with h | h <;> grind

/-- The compatible triangles. `rho` is the ratio of row weights at a site and `sig` is the
ratio of kernel entries on a link.
1. the weights are proportional on the triangle;
2. the kernels are proportional on the triangle;
3. the kernel ratio is undone by the weight ratio: `sig i j * rho i * rho j` is constant;
4. two sites share a weight ratio, and the third site has the same kernel ratio to both. -/
def Compatible (rho : Vec n) (sig : Mat n) (i j k : Fin n) : Prop :=
  (rho i = rho j ∧ rho j = rho k) ∨
  (sig i j = sig j k ∧ sig j k = sig k i) ∨
  (sig i j * rho i * rho j = sig j k * rho j * rho k ∧
    sig j k * rho j * rho k = sig k i * rho k * rho i) ∨
  ((rho i = rho j ∧ sig j k = sig k i) ∨ (rho j = rho k ∧ sig k i = sig i j) ∨
    (rho k = rho i ∧ sig i j = sig j k))

theorem triple_compatible_iff (r1 r2 r3 s1 s2 s3 : Rat) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hr3 : 0 < r3) (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) :
    (s1 * r1 + s2 * r2 + s3 * r3 = s1 * r2 + s2 * r3 + s3 * r1 ∧
      (s1 * r1) * (s2 * r2) + (s2 * r2) * (s3 * r3) + (s3 * r3) * (s1 * r1) =
        (s1 * r2) * (s2 * r3) + (s2 * r3) * (s3 * r1) + (s3 * r1) * (s1 * r2)) ↔
    ((r1 = r2 ∧ r2 = r3) ∨ (s1 = s2 ∧ s2 = s3) ∨
      (s1 * r1 * r2 = s2 * r2 * r3 ∧ s2 * r2 * r3 = s3 * r3 * r1) ∨
      ((r1 = r2 ∧ s2 = s3) ∨ (r2 = r3 ∧ s3 = s1) ∨ (r3 = r1 ∧ s1 = s2))) := by
  have n1 : r1 ≠ 0 := by grind
  have n2 : r2 ≠ 0 := by grind
  have n3 : r3 ≠ 0 := by grind
  have m1 : s1 ≠ 0 := by grind
  have m2 : s2 ≠ 0 := by grind
  have m3 : s3 ≠ 0 := by grind
  have cl : ∀ a b c : Rat, a ≠ 0 → a * b = a * c → b = c := fun a b c h e => by grind
  have cr : ∀ a b c : Rat, a ≠ 0 → b * a = c * a → b = c := fun a b c h e => by grind
  constructor
  · rintro ⟨h1, h2⟩
    rcases triple_match _ _ _ _ _ _ h1 h2 (by grind) with
      ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, _⟩
    · exact Or.inl ⟨cl _ _ _ m1 a, cl _ _ _ m2 b⟩
    · -- `s1 r1 = s1 r2`, `s2 r2 = s3 r1`
      have e := cl _ _ _ m1 a
      rw [← e] at b
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, cr _ _ _ n1 b⟩)))
    · -- `s1 r1 = s2 r3`, `s2 r2 = s1 r2`
      have e := cr _ _ _ n2 b
      rw [e] at a
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(cl _ _ _ m1 a).symm, e.symm⟩))))
    · -- `s1 r1 = s2 r3`, `s2 r2 = s3 r1`
      refine Or.inr (Or.inr (Or.inl ⟨by grind, ?_⟩))
      have : s2 * r2 * r3 = s3 * r1 * r3 := by rw [b]
      grind
    · -- `s1 r1 = s3 r1`, `s2 r2 = s1 r2`
      have e1 := cr _ _ _ n1 a
      have e2 := cr _ _ _ n2 b
      exact Or.inr (Or.inl ⟨e2.symm, by rw [e2, e1]⟩)
    · -- `s1 r1 = s3 r1`, `s2 r2 = s2 r3`
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨cl _ _ _ m2 b, (cr _ _ _ n1 a).symm⟩))))
  · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    · subst a; subst b; constructor <;> grind
    · subst a; subst b; constructor <;> grind
    · have e1 : s1 * r1 = s2 * r3 := cr _ _ _ n2 (by grind)
      have e2 : s2 * r2 = s3 * r1 := cr _ _ _ n3 (by grind)
      have e3 : s3 * r3 = s1 * r2 := cr _ _ _ n1 (by grind)
      rw [e1, e2, e3]; constructor <;> grind
    · subst a; subst b; constructor <;> grind
    · subst a; subst b; constructor <;> grind
    · subst a; subst b; constructor <;> grind

theorem ratio_cancel {b c d e : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    c / e = b / d * (c / b * (d / e)) := by grind

/-- On one triangle, every mixture closes the cycle exactly in the four compatible cases. -/
theorem cycleGap_mix_iff_compatible (B C : Mat n) (hB : IsSymm B) (hC : IsSymm C)
    (pB : ∀ i j, 0 < B i j) (pC : ∀ i j, 0 < C i j) (d e : Vec n) (hd : ∀ i, 0 < d i)
    (he : ∀ i, 0 < e i) (i j k : Fin n) :
    (∀ u v, 0 < u → 0 < v → cycleGap (mix u (scaleRows B d) v (scaleRows C e)) i j k = 0) ↔
      Compatible (fun i => d i / e i) (fun i j => C i j / B i j) i j k := by
  have dv : ∀ {x y : Rat}, 0 < x → 0 < y → 0 < x / y := fun hx hy => by
    rw [Rat.div_def]; exact Rat.mul_pos hx (Rat.inv_pos.mpr hy)
  have key := triple_compatible_iff (d i / e i) (d j / e j) (d k / e k) (C i j / B i j)
    (C j k / B j k) (C k i / B k i) (dv (hd i) (he i)) (dv (hd j) (he j)) (dv (hd k) (he k))
    (dv (pC i j) (pB i j)) (dv (pC j k) (pB j k)) (dv (pC k i) (pB k i))
  unfold Compatible
  rw [← key]
  have rA := scaleRows_isReversible B hB d hd
  have rC := scaleRows_isReversible C hC e he
  -- a common positive factor turns the mixed terms into the two symmetric sums
  let g : Rat := (B i j * B j k * B k i) * ((d i)⁻¹ * (d j)⁻¹ * (d k)⁻¹)
  have hg : g ≠ 0 := by
    have a := Rat.mul_pos (Rat.mul_pos (pB i j) (pB j k)) (pB k i)
    have b := Rat.mul_pos (Rat.mul_pos (Rat.inv_pos.mpr (hd i)) (Rat.inv_pos.mpr (hd j)))
      (Rat.inv_pos.mpr (hd k))
    have := Rat.mul_pos a b
    show (B i j * B j k * B k i) * ((d i)⁻¹ * (d j)⁻¹ * (d k)⁻¹) ≠ 0
    grind
  have cancelC : ∀ a b, scaleRows C e a b = scaleRows B d a b * (C a b / B a b * (d a / e a)) :=
    fun a b => ratio_cancel (by have := pB a b; grind) (by have := hd a; grind)
  have ratio : ∀ a b, C b a / B b a = C a b / B a b := fun a b => by rw [hB b a, hC b a]
  have prod1 : scaleRows B d i j * scaleRows B d j k * scaleRows B d k i = g := by
    show _ = (B i j * B j k * B k i) * ((d i)⁻¹ * (d j)⁻¹ * (d k)⁻¹)
    unfold scaleRows; simp only [Rat.div_def]; grind
  have prod2 : scaleRows B d i k * scaleRows B d k j * scaleRows B d j i = g := by
    show _ = (B i j * B j k * B k i) * ((d i)⁻¹ * (d j)⁻¹ * (d k)⁻¹)
    have h1 := hB i j; have h2 := hB j k; have h3 := hB k i
    unfold scaleRows; simp only [Rat.div_def]; grind
  have x1 : crossGap (scaleRows B d) (scaleRows C e) i j k = g *
      ((C i j / B i j * (d i / e i) + C j k / B j k * (d j / e j) + C k i / B k i * (d k / e k)) -
       (C i j / B i j * (d j / e j) + C j k / B j k * (d k / e k) + C k i / B k i * (d i / e i))) := by
    unfold crossGap
    simp only [cancelC, ratio j i, ratio k j, ratio i k]
    generalize scaleRows B d = A at *
    generalize C i j / B i j = s1; generalize C j k / B j k = s2; generalize C k i / B k i = s3
    generalize d i / e i = r1; generalize d j / e j = r2; generalize d k / e k = r3
    grind
  have x2 : crossGap (scaleRows C e) (scaleRows B d) i j k = g *
      (((C i j / B i j * (d i / e i)) * (C j k / B j k * (d j / e j)) +
        (C j k / B j k * (d j / e j)) * (C k i / B k i * (d k / e k)) +
        (C k i / B k i * (d k / e k)) * (C i j / B i j * (d i / e i))) -
       ((C i j / B i j * (d j / e j)) * (C j k / B j k * (d k / e k)) +
        (C j k / B j k * (d k / e k)) * (C k i / B k i * (d i / e i)) +
        (C k i / B k i * (d i / e i)) * (C i j / B i j * (d j / e j)))) := by
    unfold crossGap
    simp only [cancelC, ratio j i, ratio k j, ratio i k]
    generalize scaleRows B d = A at *
    generalize C i j / B i j = s1; generalize C j k / B j k = s2; generalize C k i / B k i = s3
    generalize d i / e i = r1; generalize d j / e j = r2; generalize d k / e k = r3
    grind
  have split : ∀ {x : Rat}, g * x = 0 → x = 0 := fun h => by
    rcases Rat.mul_eq_zero.mp h with h | h
    · exact absurd h hg
    · exact h
  simp only [cycleGap_mix_of_reversible _ _ _ _ rA rC]
  constructor
  · intro h
    have h1 := h 1 1 (by decide) (by decide)
    have h2 := h 1 2 (by decide) (by decide)
    have z1 : crossGap (scaleRows B d) (scaleRows C e) i j k = 0 := by grind
    have z2 : crossGap (scaleRows C e) (scaleRows B d) i j k = 0 := by grind
    rw [x1] at z1; rw [x2] at z2
    have := split z1; have := split z2
    constructor <;> grind
  · rintro ⟨h1, h2⟩ u v _ _
    rw [x1, x2, h1, h2]; grind

/-- All positive mixtures of two positive symmetric kernels, each with its own row weights,
stay reversible exactly when every triangle is compatible. -/
theorem all_mixtures_reversible_iff (B C : Mat n) (hB : IsSymm B) (hC : IsSymm C)
    (pB : ∀ i j, 0 < B i j) (pC : ∀ i j, 0 < C i j) (d e : Vec n) (hd : ∀ i, 0 < d i)
    (he : ∀ i, 0 < e i) :
    (∀ u v, 0 < u → 0 < v → Reversible (mix u (scaleRows B d) v (scaleRows C e))) ↔
      ∀ i j k, Compatible (fun i => d i / e i) (fun i j => C i j / B i j) i j k := by
  have pos : ∀ u v, 0 < u → 0 < v → ∀ i j, 0 < mix u (scaleRows B d) v (scaleRows C e) i j :=
    fun u v hu hv i j => by
      have a := Rat.mul_pos hu (Rat.mul_pos (pB i j) (Rat.inv_pos.mpr (hd i)))
      have b := Rat.mul_pos hv (Rat.mul_pos (pC i j) (Rat.inv_pos.mpr (he i)))
      unfold mix scaleRows; simp only [Rat.div_def]; grind
  constructor
  · intro h i j k
    exact (cycleGap_mix_iff_compatible B C hB hC pB pC d e hd he i j k).1
      fun u v hu hv => cycleGap_of_reversible _ (h u v hu hv) i j k
  · intro h u v hu hv
    exact (reversible_iff_cycleGap _ (pos u v hu hv)).2 fun i j k =>
      (cycleGap_mix_iff_compatible B C hB hC pB pC d e hd he i j k).2 (h i j k) u v hu hv

/-- Proportional row weights keep every mixture reversible. No positivity of entries needed. -/
theorem mixture_reversible_of_proportional_weights (B C : Mat n) (hB : IsSymm B)
    (hC : IsSymm C) (d : Vec n) (hd : ∀ i, 0 < d i) (c : Rat) (hc : 0 < c) (u v : Rat) :
    Reversible (mix u (scaleRows B d) v (scaleRows C (fun i => c * d i))) := by
  refine ⟨d, hd, fun i j => ?_⟩
  have h1 := hB i j; have h2 := hC i j
  have n1 : d i ≠ 0 := by have := hd i; grind
  have n2 : d j ≠ 0 := by have := hd j; grind
  have n3 : c ≠ 0 := by grind
  have l : ∀ (a b x : Rat), x ≠ 0 → x * (u * (a / x) + v * (b / (c * x))) = u * a + v * (b / c) :=
    fun a b x hx => by grind
  unfold mix scaleRows
  rw [l _ _ _ n1, l _ _ _ n2, h1, h2]

/-! ## Potentials under a change of row weights -/

/-- Some positive row weights remove the tangent curl. This is weaker than `Reversible`. -/
def WeightedPotential (A : Mat n) : Prop :=
  ∃ w : Vec n, (∀ i, 0 < w i) ∧ ZeroCurl (fun i j => w i * A i j)

theorem weightedPotential_of_reversible (A : Mat n) (h : Reversible A) : WeightedPotential A := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, hw, fun i j k => by
    have := h i j; have := h j k; have := h k i; unfold curl; grind⟩

/-- Each site prefers the next one around the triangle: `i` favours `j` over `k`,
`j` favours `k` over `i`, and `k` favours `i` over `j`. -/
def PreferenceCycle (A : Mat n) (i j k : Fin n) : Prop :=
  A i k < A i j ∧ A j i < A j k ∧ A k j < A k i

theorem weighted_curl (A : Mat n) (w : Vec n) (i j k : Fin n) :
    curl (fun i j => w i * A i j) i j k =
      w i * (A i j - A i k) + w j * (A j k - A j i) + w k * (A k i - A k j) := by
  unfold curl; grind

/-- A preference cycle leaves positive curl under every positive choice of row weights. -/
theorem weighted_curl_pos (A : Mat n) (i j k : Fin n) (h : PreferenceCycle A i j k) (w : Vec n)
    (hw : ∀ i, 0 < w i) : 0 < curl (fun i j => w i * A i j) i j k := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [weighted_curl]
  have a := Rat.mul_pos (hw i) (show 0 < A i j - A i k by grind)
  have b := Rat.mul_pos (hw j) (show 0 < A j k - A j i by grind)
  have c := Rat.mul_pos (hw k) (show 0 < A k i - A k j by grind)
  grind

theorem no_weightedPotential_of_preferenceCycle (A : Mat n) (i j k : Fin n)
    (h : PreferenceCycle A i j k) : ¬ WeightedPotential A := by
  rintro ⟨w, hw, hz⟩
  have := weighted_curl_pos A i j k h w hw
  rw [hz i j k] at this; grind

/-- One symmetric kernel can never contain a preference cycle. -/
theorem scaleRows_no_preferenceCycle (B : Mat n) (hB : IsSymm B) (d : Vec n)
    (hd : ∀ i, 0 < d i) (i j k : Fin n) : ¬ PreferenceCycle (scaleRows B d) i j k := fun h =>
  no_weightedPotential_of_preferenceCycle _ i j k h
    (weightedPotential_of_reversible _ (scaleRows_isReversible B hB d hd))

end SimplexCurl
