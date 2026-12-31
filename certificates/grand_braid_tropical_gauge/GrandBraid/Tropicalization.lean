import GrandBraid.Poly
import GrandBraid.TropicalMix

/-!
# From maxima to ordinary sums at a finite base

Every edge carries two optional integer exponents, one for each summand. The missing exponent
stands for a zero entry. At a base `q > 1` the ordinary ratio around the cycle is `q ^ Δ` times a
correction, and only edges where both summands are present contribute to the correction.
-/

namespace GrandBraid

/-! ## One edge -/

/-- The two optional exponents on a directed edge. -/
abbrev Edge := Option Int × Option Int

/-- `q ^ z`, or zero when the exponent is absent. -/
def val (q : Rat) : Option Int → Rat
  | none => 0
  | some z => q ^ z

/-- The ordinary sum on an edge. -/
def mass (q : Rat) (e : Edge) : Rat := val q e.1 + val q e.2

/-- The larger exponent, absent when both are absent. -/
def top : Edge → Option Int
  | (none, b) => b
  | (a, none) => a
  | (some a, some b) => some (max a b)

/-- The larger exponent as an integer, for edges with at least one term. -/
def peak (e : Edge) : Int := (top e).getD 0

/-- At least one summand is present. -/
def Present (e : Edge) : Prop := e.1 ≠ none ∨ e.2 ≠ none

/-- Both summands are present. -/
def Both (e : Edge) : Prop := e.1 ≠ none ∧ e.2 ≠ none

instance : DecidablePred Present := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred Both := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem neg_zpow_le_one {q : Rat} (hq : 1 < q) {z : Int} (hz : 0 ≤ z) : q ^ (-z) ≤ 1 := by
  have := zpow_le_zpow hq (show -z ≤ 0 by omega)
  rwa [Rat.zpow_zero] at this

/-- An edge is `q ^ peak` times a factor: exactly one on a single term, and
`1 + q ^ (-|a - b|)`, which lies in `(1, 2]`, on two terms. -/
theorem edge_mass_factor {q : Rat} (hq : 1 < q) (e : Edge) (he : Present e) :
    ∃ h, mass q e = q ^ peak e * h ∧ (¬ Both e → h = 1) ∧ (Both e → 1 < h ∧ h ≤ 2) := by
  match e with
  | (none, none) => simp [Present] at he
  | (some a, none) =>
    exact ⟨1, by simp [mass, val, peak, top, Rat.add_zero], fun _ => rfl, by simp [Both]⟩
  | (none, some b) =>
    exact ⟨1, by simp [mass, val, peak, top, Rat.zero_add], fun _ => rfl, by simp [Both]⟩
  | (some a, some b) =>
    have main : ∀ a b : Int, b ≤ a → q ^ a + q ^ b = q ^ a * (1 + q ^ (-(a - b))) := by
      intro a b _
      have e : b = a + -(a - b) := by omega
      have := zpow_add hq a (-(a - b))
      rw [← e] at this; rw [this]; grind
    refine ⟨1 + q ^ (-((max a b) - min a b)), ?_, by simp [Both], fun _ => ?_⟩
    · simp only [mass, val, peak, top, Option.getD_some]
      rcases Int.le_total b a with k | k
      · rw [Int.max_eq_left k, Int.min_eq_right k, main a b k]
      · rw [Int.max_eq_right k, Int.min_eq_left k, Rat.add_comm, main b a k]
    · have p := zpow_pos hq (-((max a b) - min a b))
      have := neg_zpow_le_one hq (z := max a b - min a b) (by omega)
      constructor <;> grind

/-! ## A whole cycle -/

/-- Product of the ordinary sums. -/
def cycleMass (q : Rat) (E : List Edge) : Rat := prod (E.map (mass q))

/-- Sum of the maxima. -/
def cyclePeak : List Edge → Int
  | [] => 0
  | e :: E => peak e + cyclePeak E

/-- The number of edges carrying both summands. -/
def overlaps (E : List Edge) : Nat := E.countP fun e => decide (Both e)

theorem cycleMass_factor {q : Rat} (hq : 1 < q) (E : List Edge) (hE : ∀ e ∈ E, Present e) :
    ∃ h, cycleMass q E = q ^ cyclePeak E * h ∧ (overlaps E = 0 → h = 1) ∧
      (0 < overlaps E → 1 < h) ∧ h ≤ 2 ^ overlaps E := by
  induction E with
  | nil => exact ⟨1, by simp [cycleMass, cyclePeak, Rat.zpow_zero], fun _ => rfl,
      by simp [overlaps], by simp [overlaps]⟩
  | cons e E ih =>
    obtain ⟨h, h1, h2, h3, h4⟩ := ih fun a ha => hE a (by simp [ha])
    obtain ⟨g, g1, g2, g3⟩ := edge_mass_factor hq e (hE e (by simp))
    have hp : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos (overlaps E) with k | k
      · rw [h2 k]; exact Rat.le_refl
      · exact Rat.le_of_lt (h3 k)
    refine ⟨g * h, ?_, ?_, ?_, ?_⟩
    · have : cycleMass q (e :: E) = mass q e * cycleMass q E := rfl
      rw [this, h1, g1, show cyclePeak (e :: E) = peak e + cyclePeak E from rfl, zpow_add hq]
      grind
    · intro k
      by_cases b : Both e
      · simp [overlaps, b] at k
      · rw [g2 b, h2 (by simpa [overlaps, b] using k)]; grind
    · intro k
      by_cases b : Both e
      · have := Rat.mul_le_mul_of_nonneg_left hp (show 0 ≤ g by have := g3 b; grind)
        have := g3 b; grind
      · rw [g2 b]
        have := h3 (by simpa [overlaps, b] using k); grind
    · by_cases b : Both e
      · have c : overlaps (e :: E) = overlaps E + 1 := by simp [overlaps, b]
        rw [c, Rat.pow_succ]
        have g4 := g3 b
        have a1 := Rat.mul_le_mul_of_nonneg_right g4.2 (show 0 ≤ h by grind)
        grind
      · have c : overlaps (e :: E) = overlaps E := by simp [overlaps, b]
        rw [c, g2 b]; grind

/-- The two orientations of a cycle use the same number of double edges. This holds whenever each
summand has symmetric support. -/
def SameMask : List Edge → List Edge → Prop
  | [], [] => True
  | e :: E, f :: F => ((e.1 = none ↔ f.1 = none) ∧ (e.2 = none ↔ f.2 = none)) ∧ SameMask E F
  | _, _ => False

theorem SameMask.overlaps_eq : ∀ {E F : List Edge}, SameMask E F → overlaps E = overlaps F
  | [], [], _ => rfl
  | e :: E, f :: F, h => by
    have ih := SameMask.overlaps_eq h.2
    have : Both e ↔ Both f := by unfold Both; rw [Ne, Ne, h.1.1, h.1.2]
    unfold overlaps at *
    simp only [List.countP_cons, ih, this]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- **Finite sandwich.** Let `Δ` be the difference of the sums of maxima, and let `b` count the
edges where both summands are present. If `b > 0` the ordinary ratio lies strictly between
`2 ^ (-b) q ^ Δ` and `2 ^ b q ^ Δ`. If `b = 0` it equals `q ^ Δ`. -/
theorem overlap_sandwich {q : Rat} (hq : 1 < q) (E F : List Edge) (hE : ∀ e ∈ E, Present e)
    (hF : ∀ e ∈ F, Present e) (hm : SameMask E F) :
    (0 < overlaps E →
      q ^ (cyclePeak E - cyclePeak F) / 2 ^ overlaps E < cycleMass q E / cycleMass q F ∧
      cycleMass q E / cycleMass q F < q ^ (cyclePeak E - cyclePeak F) * 2 ^ overlaps E) ∧
    (overlaps E = 0 → cycleMass q E / cycleMass q F = q ^ (cyclePeak E - cyclePeak F)) := by
  obtain ⟨h, h1, h2, h3, h4⟩ := cycleMass_factor hq E hE
  obtain ⟨g, g1, g2, g3, g4⟩ := cycleMass_factor hq F hF
  rw [← hm.overlaps_eq] at g2 g3 g4
  have key : q ^ cyclePeak E = q ^ (cyclePeak E - cyclePeak F) * q ^ cyclePeak F := by
    rw [← zpow_add hq]; congr 1; omega
  have pF := zpow_pos hq (cyclePeak F)
  have pD := zpow_pos hq (cyclePeak E - cyclePeak F)
  rw [h1, g1, key]
  generalize q ^ (cyclePeak E - cyclePeak F) = D at *
  generalize q ^ cyclePeak F = f at *
  constructor
  · intro b
    have p2 : (0 : Rat) < 2 ^ overlaps E := Rat.pow_pos (by decide)
    have h5 := h3 b; have g5 := g3 b
    generalize (2 : Rat) ^ overlaps E = T at *
    have pg : 0 < f * g := Rat.mul_pos pF (by grind)
    have pDf := Rat.mul_pos pD pF
    constructor
    · rw [Rat.lt_div_iff pg, Rat.div_def]
      have a : g * T⁻¹ ≤ 1 := by
        have := Rat.mul_le_mul_of_nonneg_right g4 (Rat.le_of_lt (Rat.inv_pos.mpr p2))
        rwa [Rat.mul_inv_cancel T (by grind)] at this
      have := Rat.mul_lt_mul_of_pos_left (show g * T⁻¹ < h by grind) pDf
      grind
    · rw [Rat.div_lt_iff pg]
      have a := Rat.mul_lt_mul_of_pos_left g5 p2
      have := Rat.mul_lt_mul_of_pos_left (show h < T * g by grind) pDf
      grind
  · intro b
    rw [h2 b, g2 b, Rat.mul_one, Rat.mul_one, Rat.mul_div_cancel (by grind)]

/-- Matrix form. Two exponent tables, each with symmetric support, and a closed walk whose edges
all lie in the union of the supports. -/
theorem cycle_sandwich {q : Rat} (hq : 1 < q) {n m : Nat} (a b : Fin n → Fin n → Option Int)
    (ha : ∀ i j, a i j = none ↔ a j i = none) (hb : ∀ i j, b i j = none ↔ b j i = none)
    (c : Fin (m + 1) → Fin n) (hc : ∀ i, a (c i) (c (i + 1)) ≠ none ∨ b (c i) (c (i + 1)) ≠ none) :
    let E := List.ofFn fun i => (a (c i) (c (i + 1)), b (c i) (c (i + 1)))
    let F := List.ofFn fun i => (a (c (i + 1)) (c i), b (c (i + 1)) (c i))
    (0 < overlaps E →
      q ^ (cyclePeak E - cyclePeak F) / 2 ^ overlaps E < cycleMass q E / cycleMass q F ∧
      cycleMass q E / cycleMass q F < q ^ (cyclePeak E - cyclePeak F) * 2 ^ overlaps E) ∧
    (overlaps E = 0 → cycleMass q E / cycleMass q F = q ^ (cyclePeak E - cyclePeak F)) := by
  intro E F
  refine overlap_sandwich hq E F ?_ ?_ ?_
  · intro e he; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he; exact hc i
  · intro e he; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    rcases hc i with h | h
    · exact Or.inl fun k => h ((ha _ _).mpr k)
    · exact Or.inr fun k => h ((hb _ _).mpr k)
  · have : ∀ l : List (Fin (m + 1)),
        SameMask (l.map fun i => (a (c i) (c (i + 1)), b (c i) (c (i + 1))))
          (l.map fun i => (a (c (i + 1)) (c i), b (c (i + 1)) (c i))) := by
      intro l
      induction l with
      | nil => trivial
      | cons i l ih => exact ⟨⟨ha _ _, hb _ _⟩, ih⟩
    simp only [E, F, ofFn_eq_map]; exact this _

/-- One double edge and two single edges: both sums of maxima are `3`, and the ratio at base two
is `5/6`. -/
theorem one_overlap_example :
    let E : List Edge := [(some 0, none), (none, some 1), (some 0, some 2)]
    let F : List Edge := [(some 0, none), (none, some 3), (some 0, some (-1))]
    cyclePeak E = 3 ∧ cyclePeak F = 3 ∧ overlaps E = 1 ∧
      cycleMass 2 E / cycleMass 2 F = 5 / 6 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel⟩

/-- With some edges supplied by one summand alone, a fixed offset `D` is added to the hinge
difference over the shared edges. Balance at every shift means zero offset and equal multisets. -/
theorem sparse_all_iff_offset_zero_perm (D : Rat) (x y : List Rat) :
    (∀ l, D + gap x y l = 0) ↔ D = 0 ∧ x.Perm y := by
  constructor
  · intro h
    let s := total ((x ++ y).map hinge)
    have small : ∀ a ∈ x ++ y, -s + a ≤ 0 := fun a ha => by
      have h1 := le_total (l := (x ++ y).map hinge) (fun b hb => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb; exact hinge_nonneg c)
        (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have h2 : a ≤ hinge a := by unfold hinge; grind
      show -total ((x ++ y).map hinge) + a ≤ 0
      grind
    have h0 := h (-s)
    have g0 : gap x y (-s) = 0 := by
      unfold gap
      rw [total_hinge_small x _ fun a ha => small a (by simp [ha]),
        total_hinge_small y _ fun a ha => small a (by simp [ha])]; grind
    have hD : D = 0 := by grind
    exact ⟨hD, (gap_all_iff_perm x y).mp fun l => by have := h l; grind⟩
  · rintro ⟨rfl, h⟩ l
    rw [(gap_all_iff_perm x y).mpr h l]; grind

/-- For exponent data, balance at every shift in max-plus terms and balance at every positive
parameter in ordinary terms are the same condition. -/
theorem tropical_iff_ordinary {q : Rat} (hq : 1 < q) (x y : List Int) :
    (∀ l, gap (x.map (fun z : Int => (z : Rat))) (y.map (fun z : Int => (z : Rat))) l = 0) ↔
      ∀ t, 0 < t → linProd (x.map (q ^ ·)) t = linProd (y.map (q ^ ·)) t := by
  have inj : ∀ f : Int → Rat, (∀ a b, f a = f b → a = b) →
      ((x.map f).Perm (y.map f) ↔ x.Perm y) := by
    intro f hf
    refine ⟨fun h => ?_, fun h => h.map f⟩
    refine List.perm_iff_count.mpr fun a => ?_
    have cm : ∀ l : List Int, (l.map f).count (f a) = l.count a := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih =>
        simp only [List.map_cons, List.count_cons, ih]
        by_cases k : b = a
        · simp [k]
        · have : f b ≠ f a := fun e => k (hf _ _ e)
          simp [k, this]
    have := List.perm_iff_count.mp h (f a)
    rwa [cm, cm] at this
  have pos : ∀ l : List Int, ∀ a ∈ l.map (q ^ ·), 0 < a := fun l a ha => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp ha; exact zpow_pos hq z
  rw [gap_all_iff_perm, linProd_all_iff_perm _ _ (pos x) (pos y),
    inj _ fun a b h => Rat.intCast_inj.mp h, inj _ fun a b h => zpow_inj hq h]

/-! ## Strict comparisons -/

/-- The larger exponent of `w` exceeds every exponent of `l`, and `w` is present. -/
def Beats (w l : Edge) : Prop := ∃ z, top w = some z ∧ ∀ z', top l = some z' → z' < z

theorem mass_le_two_top {q : Rat} (hq : 1 < q) (l : Edge) (z : Int)
    (h : ∀ z', top l = some z' → z' ≤ z) : mass q l ≤ 2 * q ^ z := by
  have p := zpow_pos hq z
  have le : ∀ a : Int, a ≤ z → q ^ a ≤ q ^ z := fun a ha => zpow_le_zpow hq ha
  match l with
  | (none, none) => simp only [mass, val]; grind
  | (some a, none) => have := le a (h a rfl); simp only [mass, val]; grind
  | (none, some b) => have := le b (h b rfl); simp only [mass, val]; grind
  | (some a, some b) =>
    have hm := h (max a b) rfl
    have h1 := le a (by omega); have h2 := le b (by omega)
    simp only [mass, val]; grind

theorem top_le_mass {q : Rat} (hq : 1 < q) (w : Edge) (z : Int) (h : top w = some z) :
    q ^ z ≤ mass q w ∧ (Both w → q ^ z < mass q w) := by
  match w with
  | (none, none) => simp [top] at h
  | (some a, none) =>
    simp only [top, Option.some.injEq] at h; subst h
    refine ⟨by simp only [mass, val]; grind, by simp [Both]⟩
  | (none, some b) =>
    simp only [top, Option.some.injEq] at h; subst h
    refine ⟨by simp only [mass, val]; grind, by simp [Both]⟩
  | (some a, some b) =>
    simp only [top, Option.some.injEq] at h; subst h
    have h1 := zpow_pos hq a; have h2 := zpow_pos hq b
    have : q ^ (max a b) < q ^ a + q ^ b := by
      rcases Int.le_total a b with k | k
      · rw [Int.max_eq_right k]; grind
      · rw [Int.max_eq_left k]; grind
    simp only [mass, val]
    exact ⟨Rat.le_of_lt this, fun _ => this⟩

/-- A strict comparison of maxima survives in ordinary sums at every base above two, and at base
two whenever the winner has both terms. -/
theorem beats_lift {q : Rat} (hq : 2 ≤ q) (w l : Edge) (h : Beats w l) (hs : 2 < q ∨ Both w) :
    mass q l < mass q w := by
  obtain ⟨z, hz, hl⟩ := h
  have hq1 : 1 < q := by grind
  have a := mass_le_two_top hq1 l (z - 1) fun z' h' => by have := hl z' h'; omega
  have b := top_le_mass hq1 w z hz
  have e : q ^ z = q * q ^ (z - 1) := by
    have := zpow_add hq1 1 (z - 1)
    rw [Rat.zpow_one] at this; rw [← this]; congr 1; omega
  have p := zpow_pos hq1 (z - 1)
  have c := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt p)
  rcases hs with s | s
  · have := Rat.mul_lt_mul_of_pos_right s p; grind
  · have := b.2 s; grind

/-- Every strict max-plus preference cycle of integer tables is a preference cycle of the ordinary
sum at every base `q ≥ 2`. No positive row weighting then has a potential. -/
theorem dense_pref_lift {q : Rat} (hq : 2 ≤ q) {n m : Nat} (a b : Fin n → Fin n → Int)
    (c : Fin (m + 1) → Fin n)
    (h : ∀ i, max (a (c (i + 1)) (c i)) (b (c (i + 1)) (c i)) <
      max (a (c (i + 1)) (c (i + 1 + 1))) (b (c (i + 1)) (c (i + 1 + 1)))) :
    PrefCycle (fun i j => q ^ a i j + q ^ b i j) c ∧
      ¬ ∃ w p : Fin n → Rat, (∀ i, 0 < w i) ∧ ∀ i j,
        w i * (q ^ a i j + q ^ b i j) - w j * (q ^ a j i + q ^ b j i) = p j - p i := by
  have hc : PrefCycle (fun i j => q ^ a i j + q ^ b i j) c := fun i =>
    beats_lift hq (some _, some _) (some _, some _)
      ⟨_, rfl, fun z' hz' => by simp only [top, Option.some.injEq] at hz'; have := h i; omega⟩
      (Or.inr ⟨by simp, by simp⟩)
  exact ⟨hc, (no_weighted_potential_of_prefCycle _ c hc).1⟩

/-- With absent entries the same lift holds at every base above two. -/
theorem sparse_pref_lift {q : Rat} (hq : 2 < q) {n m : Nat} (a b : Fin n → Fin n → Option Int)
    (c : Fin (m + 1) → Fin n)
    (h : ∀ i, Beats (a (c (i + 1)) (c (i + 1 + 1)), b (c (i + 1)) (c (i + 1 + 1)))
      (a (c (i + 1)) (c i), b (c (i + 1)) (c i))) :
    PrefCycle (fun i j => mass q (a i j, b i j)) c := fun i =>
  beats_lift (Rat.le_of_lt hq) _ _ (h i) (Or.inl hq)

/-- Base two is not enough with absent entries. In this triangle every row has a strict max-plus
preference, each support is a tree, and row zero is an exact tie at base two. -/
theorem sparse_tie :
    let a : Fin 3 → Fin 3 → Option Int := fun i j =>
      ([[none, some (-1), some (-2)], [some (-2), none, none], [some (-3), none, none]][i])[j]!
    let b : Fin 3 → Fin 3 → Option Int := fun i j =>
      ([[none, none, some (-2)], [none, none, some (-1)], [some (-1), some (-2), none]][i])[j]!
    (∀ i, Beats (a i (i + 1), b i (i + 1)) (a i (i + 2), b i (i + 2))) ∧
      mass 2 (a 0 1, b 0 1) = mass 2 (a 0 2, b 0 2) := by
  intro a b
  refine ⟨fun i => ?_, by decide +kernel⟩
  match i with
  | 0 => exact ⟨-1, rfl, fun z' h => by have : some (-2) = some z' := h; simp at this; omega⟩
  | 1 => exact ⟨-1, rfl, fun z' h => by have : some (-2) = some z' := h; simp at this; omega⟩
  | 2 => exact ⟨-1, rfl, fun z' h => by have : some (-2) = some z' := h; simp at this; omega⟩

/-- Normalizing the two summands separately can reverse a comparison. Both tables are gauged
symmetric tables with row maximum zero, and every max-plus preference on the triangle is strict.
Row two flips after separate normalization at base two. -/
theorem separate_normalization_reverses :
    let a : Fin 3 → Fin 3 → Int := fun i j => ([[0, -1, -2], [-2, 0, -4], [-1, -2, 0]][i])[j]!
    let b : Fin 3 → Fin 3 → Int := fun i j => ([[0, 0, -1], [-2, 0, 0], [-5, -2, 0]][i])[j]!
    let A : Mat 3 := fun i j => 2 ^ a i j / fsum fun k => 2 ^ a i k
    let B : Mat 3 := fun i j => 2 ^ b i j / fsum fun k => 2 ^ b i k
    (a 0 1 + a 1 2 + a 2 0 = a 1 0 + a 2 1 + a 0 2 ∧ b 0 1 + b 1 2 + b 2 0 = b 1 0 + b 2 1 + b 0 2) ∧
    (∀ i : Fin 3, max (a i (i + 2)) (b i (i + 2)) < max (a i (i + 1)) (b i (i + 1))) ∧
    (A 2 0 + B 2 0) - (A 2 1 + B 2 1) = -8 / 287 := by
  refine ⟨by decide, by decide, by decide +kernel⟩

end GrandBraid
