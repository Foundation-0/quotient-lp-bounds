import GrandBraid.CycleData

/-!
# The max-plus mixture of two gauged symmetric tables

`mixMax` is the entrywise maximum of `S₁ i j - φ₁ i` and `l + S₂ i j - φ₂ i`. Along a closed walk
its discrepancy is a difference of two sums of hinges. This file proves that formula, the
vanishing tails, the exact area, and the equality of multisets that decides balance at every `l`.
-/

namespace GrandBraid

/-- The hinge difference `Σ max(0, l + x) - Σ max(0, l + y)`. -/
def gap (x y : List Rat) (l : Rat) : Rat :=
  total (x.map fun a => hinge (l + a)) - total (y.map fun a => hinge (l + a))

/-- A symmetric score minus a row gauge. -/
def gauged {n : Nat} (S : Mat n) (p : Fin n → Rat) : Mat n := fun i j => S i j - p i

/-- Entrywise maximum, with the second table shifted by `l`. -/
def mixMax {n : Nat} (A B : Mat n) (l : Rat) : Mat n := fun i j => max (A i j) (l + B i j)

theorem max_eq_hinge (a b : Rat) : max a b = a + hinge (b - a) := by unfold hinge; grind

/-- The discrepancy of a mixture along any closed walk is a hinge difference. The gauge
difference is `α i = φ₁ - φ₂` at the vertices and `σ i = S₂ - S₁` on the edges. -/
theorem gap_eq_hinges {n m : Nat} (S T : Mat n) (hS : Symm S) (hT : Symm T) (p r : Fin n → Rat)
    (l : Rat) (c : Fin (m + 1) → Fin n) :
    let α := fun i => p (c i) - r (c i)
    let σ := fun i => T (c i) (c (i + 1)) - S (c i) (c (i + 1))
    cycleGap (mixMax (gauged S p) (gauged T r) l) c =
      gap (List.ofFn (xs α σ)) (List.ofFn (ys α σ)) l := by
  intro α σ
  have f : ∀ i, mixMax (gauged S p) (gauged T r) l (c i) (c (i + 1)) =
      (S (c i) (c (i + 1)) - p (c i)) + hinge (l + xs α σ i) := fun i => by
    simp only [mixMax, gauged, max_eq_hinge, xs, α, σ]; congr 2; grind
  have b : ∀ i, mixMax (gauged S p) (gauged T r) l (c (i + 1)) (c i) =
      (S (c i) (c (i + 1)) - p (c (i + 1))) + hinge (l + ys α σ i) := fun i => by
    simp only [mixMax, gauged, max_eq_hinge, ys, α, σ, hS (c (i + 1)) (c i),
      hT (c (i + 1)) (c i)]; congr 2; grind
  have k := fsum_rotate fun i => p (c i)
  unfold cycleGap
  rw [fsum_congr f, fsum_congr b, fsum_add, fsum_add, fsum_sub, fsum_sub, k]
  simp only [gap, ofFn_eq_map, List.map_map, fsum_eq, Function.comp_def]
  grind

/-! ## Tails -/

theorem total_hinge_large (x : List Rat) (l : Rat) (h : ∀ a ∈ x, 0 ≤ l + a) :
    total (x.map fun a => hinge (l + a)) = (x.length : Rat) * l + total x := by
  induction x with
  | nil => simp; grind
  | cons a x ih =>
    have := ih fun b hb => h b (by simp [hb])
    simp only [List.map_cons, total_cons, List.length_cons, this, hinge_of_nonneg (h a (by simp))]
    have e : ((x.length + 1 : Nat) : Rat) = (x.length : Rat) + 1 := by simp
    rw [e]; grind

theorem total_hinge_small (x : List Rat) (l : Rat) (h : ∀ a ∈ x, l + a ≤ 0) :
    total (x.map fun a => hinge (l + a)) = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := ih fun b hb => h b (by simp [hb])
    simp only [List.map_cons, total_cons, this, hinge_of_nonpos (h a (by simp))]; grind

/-- Below every knot, and above every knot for balanced lists, the discrepancy is zero. -/
theorem gap_zero_tails (x y : List Rat) (hlen : x.length = y.length) (hsum : total x = total y)
    (l : Rat) (h : (∀ a ∈ x ++ y, l + a ≤ 0) ∨ (∀ a ∈ x ++ y, 0 ≤ l + a)) : gap x y l = 0 := by
  unfold gap
  rcases h with h | h
  · rw [total_hinge_small x l fun a ha => h a (by simp [ha]),
      total_hinge_small y l fun a ha => h a (by simp [ha])]; grind
  · rw [total_hinge_large x l fun a ha => h a (by simp [ha]),
      total_hinge_large y l fun a ha => h a (by simp [ha]), hlen, hsum]; grind

/-- The discrepancy scales with the data. -/
theorem gap_scale (x y : List Rat) (l c : Rat) (hc : 0 < c) :
    gap (x.map (c * ·)) (y.map (c * ·)) (c * l) = c * gap x y l := by
  have key : ∀ a, hinge (c * l + c * a) = c * hinge (l + a) := fun a => by
    have e : c * l + c * a = c * (l + a) := by grind
    rw [e]
    rcases Rat.le_total (a := 0) (b := l + a) with h | h
    · rw [hinge_of_nonneg h, hinge_of_nonneg (Rat.mul_nonneg (by grind) h)]
    · have := Rat.mul_nonneg (show 0 ≤ c by grind) (show 0 ≤ -(l + a) by grind)
      rw [hinge_of_nonpos h, hinge_of_nonpos (by grind)]; grind
  unfold gap
  simp only [List.map_map, Function.comp_def, key, total_map_mul_left]; grind

/-! ## Exact area -/

/-- The trapezoid sum of `f` over consecutive points of a grid. -/
def trapezoids (f : Rat → Rat) : List Rat → Rat
  | [] => 0
  | [_] => 0
  | u :: v :: g => (v - u) / 2 * (f u + f v) + trapezoids f (v :: g)

/-- Between two neighbouring points with no knot strictly inside, the discrepancy is affine.
Trapezoid sums over such a grid are therefore exact areas. -/
theorem gap_affine_between (x y : List Rat) (u v s : Rat) (hu : u ≤ s) (hv : s ≤ v)
    (h : ∀ a ∈ x ++ y, -a ≤ u ∨ v ≤ -a) :
    (v - u) * gap x y s = (v - s) * gap x y u + (s - u) * gap x y v := by
  have key : ∀ z : List Rat, (∀ a ∈ z, -a ≤ u ∨ v ≤ -a) →
      (v - u) * total (z.map fun a => hinge (s + a)) =
        (v - s) * total (z.map fun a => hinge (u + a)) +
          (s - u) * total (z.map fun a => hinge (v + a)) := by
    intro z hz
    induction z with
    | nil => simp; grind
    | cons a z ih =>
      have i := ih fun b hb => hz b (by simp [hb])
      have : (v - u) * hinge (s + a) = (v - s) * hinge (u + a) + (s - u) * hinge (v + a) := by
        rcases hz a (by simp) with k | k
        · rw [hinge_of_nonneg (z := s + a) (by grind), hinge_of_nonneg (z := u + a) (by grind),
            hinge_of_nonneg (z := v + a) (by grind)]; grind
        · rw [hinge_of_nonpos (z := s + a) (by grind), hinge_of_nonpos (z := u + a) (by grind),
            hinge_of_nonpos (z := v + a) (by grind)]; grind
      simp only [List.map_cons, total_cons]; grind
  have h1 := key x fun a ha => h a (by simp [ha])
  have h2 := key y fun a ha => h a (by simp [ha])
  unfold gap; grind

theorem trapezoids_hinge (a u : Rat) (g : List Rat) (hg : (u :: g).Pairwise (· < ·))
    (h : -a ≤ u ∨ -a ∈ u :: g) :
    trapezoids (fun s => hinge (s + a)) (u :: g) =
      hinge ((u :: g).getLast (by simp) + a) * hinge ((u :: g).getLast (by simp) + a) / 2 -
        hinge (u + a) * hinge (u + a) / 2 := by
  induction g generalizing u with
  | nil => simp [trapezoids]; grind
  | cons v g ih =>
    have huv : u < v := (List.pairwise_cons.mp hg).1 v (by simp)
    have hg' := (List.pairwise_cons.mp hg).2
    rw [List.getLast_cons (by simp)]
    simp only [trapezoids]
    by_cases k : -a ≤ u
    · rw [ih v hg' (Or.inl (by grind)), hinge_of_nonneg (z := u + a) (by grind),
        hinge_of_nonneg (z := v + a) (by grind)]
      grind
    · have hm : -a ∈ v :: g := by
        rcases h with h | h
        · exact absurd h k
        · rcases List.mem_cons.mp h with e | e
          · exact absurd (by grind) k
          · exact e
      have hv : v ≤ -a := by
        rcases List.mem_cons.mp hm with e | e
        · grind
        · have := (List.pairwise_cons.mp hg').1 _ e; grind
      rw [ih v hg' (Or.inr hm), hinge_of_nonpos (z := u + a) (by grind),
        hinge_of_nonpos (z := v + a) (by grind)]
      grind

/-- The exact area under the discrepancy, over any increasing grid containing every knot. -/
theorem trapezoids_eq_area (x y : List Rat) (hlen : x.length = y.length)
    (hsum : total x = total y) (g : List Rat) (hg : g.Pairwise (· < ·))
    (hk : ∀ a ∈ x ++ y, -a ∈ g) :
    trapezoids (gap x y) g = (total (x.map fun a => a * a) - total (y.map fun a => a * a)) / 2 := by
  have lin : ∀ (z : List Rat) (g : List Rat),
      trapezoids (fun s => total (z.map fun a => hinge (s + a))) g =
        total (z.map fun a => trapezoids (fun s => hinge (s + a)) g) := by
    intro z g
    induction g with
    | nil => induction z with
      | nil => rfl
      | cons a z ih => simp only [trapezoids, List.map_cons, total_cons] at *; grind
    | cons u g ih => cases g with
      | nil => induction z with
        | nil => rfl
        | cons a z ih => simp only [trapezoids, List.map_cons, total_cons] at *; grind
      | cons v g =>
        simp only [trapezoids] at *
        rw [ih, total_map_add, total_map_mul_left, total_map_add]
  have sub : ∀ g, trapezoids (gap x y) g =
      trapezoids (fun s => total (x.map fun a => hinge (s + a))) g -
        trapezoids (fun s => total (y.map fun a => hinge (s + a))) g := by
    intro g
    induction g with
    | nil => simp [trapezoids]; grind
    | cons u g ih => cases g with
      | nil => simp [trapezoids]; grind
      | cons v g => simp only [trapezoids] at *; rw [ih]; unfold gap; grind
  match g, hg, hk with
  | [], _, hk =>
    cases x with
    | nil =>
      cases y with
      | nil => simp [trapezoids]; grind
      | cons b y => simp at hlen
    | cons a x => exact absurd (hk a (by simp)) (by simp)
  | u :: g, hg, hk =>
    let e := (u :: g).getLast (by simp)
    have le_last : ∀ (g : List Rat) (u : Rat) (h : (u :: g).Pairwise (· < ·)), ∀ b ∈ u :: g,
        b ≤ (u :: g).getLast (by simp) := by
      intro g
      induction g with
      | nil => intro u _ b hb; simp at hb; subst hb; exact Rat.le_refl
      | cons v g ih =>
        intro u h b hb
        rw [List.getLast_cons (by simp)]
        have h' := (List.pairwise_cons.mp h).2
        rcases List.mem_cons.mp hb with k | k
        · have := ih v h' v (by simp)
          have := (List.pairwise_cons.mp h).1 v (by simp); grind
        · exact ih v h' b k
    have first : ∀ b ∈ u :: g, u ≤ b := fun b hb => by
      rcases List.mem_cons.mp hb with k | k
      · grind
      · have := (List.pairwise_cons.mp hg).1 b k; grind
    have one : ∀ z : List Rat, (∀ a ∈ z, -a ∈ u :: g) →
        total (z.map fun a => trapezoids (fun s => hinge (s + a)) (u :: g)) =
          (z.length : Rat) * (e * e / 2) + e * total z + total (z.map fun a => a * a) / 2 := by
      intro z hz
      induction z with
      | nil => simp; grind
      | cons a z ih =>
        have i := ih fun b hb => hz b (by simp [hb])
        have hm := hz a (by simp)
        have t := trapezoids_hinge a u g hg (Or.inr hm)
        have b1 := le_last g u hg _ hm
        have b2 := first _ hm
        rw [hinge_of_nonpos (z := u + a) (by grind),
          hinge_of_nonneg (z := (u :: g).getLast (by simp) + a) (by grind)] at t
        have c : ((z.length + 1 : Nat) : Rat) = (z.length : Rat) + 1 := by simp
        simp only [List.map_cons, total_cons, List.length_cons, i, t, c]
        show (e + a) * (e + a) / 2 - 0 * 0 / 2 + _ = _
        grind
    rw [sub, lin, lin, one x fun a ha => hk a (by simp [ha]), one y fun a ha => hk a (by simp [ha]),
      hlen, hsum]
    grind

/-- Half the difference of second moments is the signed sum `Σ σ i (α i - α (i + 1))`. -/
theorem area_eq_signed_sum {m : Nat} (α σ : Fin (m + 1) → Rat) :
    (total ((List.ofFn (xs α σ)).map fun a => a * a) -
      total ((List.ofFn (ys α σ)).map fun a => a * a)) / 2 =
        fsum fun i => σ i * (α i - α (i + 1)) := by
  have h1 : total ((List.ofFn (xs α σ)).map fun a => a * a) - total ((List.ofFn (ys α σ)).map
      fun a => a * a) = fsum fun i => xs α σ i * xs α σ i - ys α σ i * ys α σ i := by
    rw [fsum_sub]; simp only [fsum_eq, ofFn_eq_map, List.map_map, Function.comp_def]
  have h2 : (fsum fun i => xs α σ i * xs α σ i - ys α σ i * ys α σ i) =
      fsum fun i => 2 * (σ i * (α i - α (i + 1))) + (α i * α i - α (i + 1) * α (i + 1)) :=
    fsum_congr fun i => by simp only [xs, ys]; grind
  have h3 := fsum_rotate fun i => α i * α i
  rw [h1, h2, fsum_add, fsum_mul_left, fsum_sub, h3]; grind

/-! ## Balance at every shift -/

/-- Some radius isolates `z` from every other entry of a list. -/
theorem exists_isolating (z : Rat) (l : List Rat) :
    ∃ e : Rat, 0 < e ∧ ∀ a ∈ l, a = z ∨ a ≤ z - e ∨ z + e ≤ a := by
  induction l with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons b l ih =>
    obtain ⟨e, he, h⟩ := ih
    rcases lt_tri b z with k | k | k
    · refine ⟨min e (z - b), by grind, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with i | i
      · grind
      · rcases h a i with j | j | j <;> grind
    · refine ⟨e, he, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with i | i
      · grind
      · exact h a i
    · refine ⟨min e (b - z), by grind, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with i | i
      · grind
      · rcases h a i with j | j | j <;> grind

/-- A centred second difference at an isolated knot counts how often the knot occurs. -/
theorem second_difference (z e : Rat) (he : 0 < e) (l : List Rat)
    (h : ∀ a ∈ l, a = z ∨ a ≤ z - e ∨ z + e ≤ a) :
    total (l.map fun a => hinge (-z + e + a)) + total (l.map fun a => hinge (-z - e + a)) -
      2 * total (l.map fun a => hinge (-z + a)) = (l.count z : Rat) * e := by
  induction l with
  | nil => simp; grind
  | cons a l ih =>
    have i := ih fun b hb => h b (by simp [hb])
    have c : (((a :: l).count z : Nat) : Rat) = (l.count z : Rat) + if a = z then 1 else 0 := by
      rw [List.count_cons]; by_cases k : a = z <;> simp [k, Rat.add_zero]
    rw [c]
    simp only [List.map_cons, total_cons]
    have : hinge (-z + e + a) + hinge (-z - e + a) - 2 * hinge (-z + a) =
        (if a = z then 1 else 0) * e := by
      unfold hinge
      rcases h a (by simp) with k | k | k <;> grind
    grind

/-- The mixture is balanced at every shift exactly when the two lists are rearrangements of each
other. No assumption on lengths or sums is needed. -/
theorem gap_all_iff_perm (x y : List Rat) : (∀ l, gap x y l = 0) ↔ x.Perm y := by
  constructor
  · intro h
    refine List.perm_iff_count.mpr fun z => ?_
    obtain ⟨e, he, iso⟩ := exists_isolating z (x ++ y)
    have h1 := second_difference z e he x fun a ha => iso a (by simp [ha])
    have h2 := second_difference z e he y fun a ha => iso a (by simp [ha])
    have a := h (-z + e); have b := h (-z - e); have c := h (-z)
    unfold gap at a b c
    have : ((x.count z : Rat) - (y.count z : Rat)) * e = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with k | k
    · exact Rat.natCast_inj.mp (by grind)
    · grind
  · intro h l
    unfold gap; rw [total_perm (h.map _)]; grind

/-! ## Two worked examples -/

/-- The lists `(0, 3, 3)` and `(1, 1, 4)`: zero area, one sign change, zero outside `(-4, 0)`. -/
theorem triangle_flip :
    gap [0, 3, 3] [1, 1, 4] (-4) = 0 ∧ gap [0, 3, 3] [1, 1, 4] (-3) = -1 ∧
    gap [0, 3, 3] [1, 1, 4] (-2) = 0 ∧ gap [0, 3, 3] [1, 1, 4] (-1) = 1 ∧
    gap [0, 3, 3] [1, 1, 4] 0 = 0 ∧ ¬ ([0, 3, 3] : List Rat).Perm [1, 1, 4] ∧
    trapezoids (gap [0, 3, 3] [1, 1, 4]) [-4, -3, -1, 0] = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The gauges `(0, 1, -1)` and scores `(0, 2, 4)` that produce these lists. -/
theorem triangle_flip_data :
    List.ofFn (xs (m := 2) (fun i => [0, 1, -1][i]) (fun i => [0, 2, 4][i])) = [0, 3, 3] ∧
    List.ofFn (ys (m := 2) (fun i => [0, 1, -1][i]) (fun i => [0, 2, 4][i])) = [1, 1, 4] := by
  constructor <;> decide +kernel

/-- Outside the open interval `(-4, 0)` the triangle has discrepancy exactly zero. -/
theorem triangle_flip_support (l : Rat) (h : l ≤ -4 ∨ 0 ≤ l) :
    gap [0, 3, 3] [1, 1, 4] l = 0 := by
  have e : total [0, 3, 3] = total [1, 1, 4] := by decide +kernel
  refine gap_zero_tails [0, 3, 3] [1, 1, 4] rfl e l ?_
  rcases h with h | h
  · left; intro a ha; simp at ha; grind
  · right; intro a ha; simp at ha; grind

/-- On a square a sign change may pass through a whole interval of zeros. -/
theorem square_plateau :
    gap [0, 2, 5, 5] [1, 1, 4, 6] (-5) = -1 ∧ gap [0, 2, 5, 5] [1, 1, 4, 6] (-1) = 1 ∧
    ∀ l, -4 ≤ l → l ≤ -2 → gap [0, 2, 5, 5] [1, 1, 4, 6] l = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, fun l h1 h2 => ?_⟩
  simp only [gap, List.map_cons, List.map_nil, total_cons, total_nil]
  rw [hinge_of_nonpos (z := l + 0) (by grind), hinge_of_nonpos (z := l + 2) (by grind),
    hinge_of_nonneg (z := l + 5) (by grind), hinge_of_nonpos (z := l + 1) (by grind),
    hinge_of_nonneg (z := l + 4) (by grind), hinge_of_nonneg (z := l + 6) (by grind)]
  grind

end GrandBraid
