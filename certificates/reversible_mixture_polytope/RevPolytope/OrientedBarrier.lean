import RevPolytope.Basic

/-!
# The oriented-subgraph barrier

Every reversible stochastic matrix `P = D⁻¹ S` puts weight at most `|U| - 1` on the arrows of any
oriented graph inside `U`. Equality on three or more vertices forces an inward star whose leaves
send all of their weight to the centre. A directed cycle or a strongly connected orientation has no
such star, so the inequality is strict there, for `S ≥ 0` with positive row sums, and stays strict
for every finite convex combination.
-/

namespace RevPolytope

variable {N : Nat}

/-- Selected affinity on the arrow `i → j`. -/
def sel (E : Rel N) (U : VSet N) (S : Mat N) : Mat N := fun i j =>
  if U i && U j && E i j then S i j else 0

/-- Selected outgoing affinity. -/
def outw (E : Rel N) (U : VSet N) (S : Mat N) (i : Fin N) : Rat := ∑ j, sel E U S i j

/-- Selected incoming affinity. -/
def inw (E : Rel N) (U : VSet N) (S : Mat N) (i : Fin N) : Rat := ∑ j, sel E U S j i

/-- Total selected affinity. -/
def totw (E : Rel N) (U : VSet N) (S : Mat N) : Rat := ∑ i, ∑ j, sel E U S i j

/-- The cleared slack identity behind the barrier. -/
theorem slack_identity (o b d W : Rat) :
    d * W - W * o - d * b = (d - o - b) * (W - b) + b * (W - o - b) := by grind

section
variable {E : Rel N} {U : VSet N} {S : Mat N}

theorem sel_nonneg (hS : ∀ i j, 0 ≤ S i j) (i j : Fin N) : 0 ≤ sel E U S i j := by
  unfold sel; split
  · exact hS i j
  · exact Rat.le_refl

theorem outw_nonneg (hS : ∀ i j, 0 ≤ S i j) (i : Fin N) : 0 ≤ outw E U S i :=
  fsum_nonneg fun j => sel_nonneg hS i j

theorem inw_nonneg (hS : ∀ i j, 0 ≤ S i j) (i : Fin N) : 0 ≤ inw E U S i :=
  fsum_nonneg fun j => sel_nonneg hS j i

theorem sum_inw : ∑ i, inw E U S i = totw E U S := (fsum_swap _).symm

/-- Outgoing and incoming selected affinity share the row budget. -/
theorem out_add_in_le_deg (hE : Oriented E) (hs : ∀ i j, S i j = S j i) (hS : ∀ i j, 0 ≤ S i j)
    (i : Fin N) : outw E U S i + inw E U S i ≤ ∑ j, S i j := by
  unfold outw inw
  rw [← sum_add]
  refine fsum_le fun j => ?_
  have h1 := hE i j
  have h2 := hS i j
  have h3 := hs i j
  unfold sel
  by_cases ha : E i j = true
  · have hb := h1 ha
    simp only [hb, Bool.and_false, Bool.false_eq_true, ite_false]
    split <;> grind
  · simp only [ha, Bool.and_false, Bool.false_eq_true, ite_false]
    split <;> grind

/-- Outgoing, incoming and any further selected affinity share the total. -/
theorem out_add_in_add_le_tot (hE : Oriented E) (hS : ∀ i j, 0 ≤ S i j) (i a b : Fin N)
    (ha : a ≠ i) (hb : b ≠ i) :
    outw E U S i + inw E U S i + sel E U S a b ≤ totw E U S := by
  have h0 : sel E U S i i = 0 := by
    have := hE i i
    unfold sel
    by_cases h : E i i = true
    · rw [this h] at h; exact absurd h (by decide)
    · simp [h]
  have key : ∑ x, (((if x = i then outw E U S x else 0) + sel E U S x i) +
      (if x = a then sel E U S x b else 0)) ≤ ∑ x, outw E U S x := by
    refine fsum_le fun x => ?_
    by_cases hx : x = i
    · subst hx; simp only [ite_true, h0, Ne.symm ha, ite_false]; grind
    · simp only [hx, ite_false]
      by_cases hxa : x = a
      · subst hxa
        simp only [ite_true]
        have : ∑ y, ((if y = i then sel E U S x y else 0) + (if y = b then sel E U S x y else 0)) ≤
            ∑ y, sel E U S x y := by
          refine fsum_le fun y => ?_
          have := sel_nonneg (E := E) (U := U) hS x y
          by_cases h1 : y = i
          · subst h1; simp only [ite_true, Ne.symm hb, ite_false]; grind
          · simp only [h1, ite_false]; split <;> grind
        rw [sum_add, fsum_single, fsum_single] at this
        unfold outw; grind
      · simp only [hxa, ite_false]
        have := le_fsum (fun y => sel_nonneg (E := E) (U := U) hS x y) i
        unfold outw; grind
  rw [sum_add, sum_add, fsum_single i (outw E U S), fsum_single a fun x => sel E U S x b] at key
  exact key

theorem out_add_in_le_tot (hE : Oriented E) (hS : ∀ i j, 0 ≤ S i j) (i : Fin N) :
    outw E U S i + inw E U S i ≤ totw E U S := by
  have h0 : sel E U S i i = 0 := by
    have := hE i i
    unfold sel
    by_cases h : E i i = true
    · rw [this h] at h; exact absurd h (by decide)
    · simp [h]
  have key : ∑ x, ((if x = i then outw E U S x else 0) + sel E U S x i) ≤ ∑ x, outw E U S x := by
    refine fsum_le fun x => ?_
    by_cases hx : x = i
    · subst hx; simp only [ite_true, h0]; grind
    · simp only [hx, ite_false]
      have := le_fsum (fun y => sel_nonneg (E := E) (U := U) hS x y) i
      unfold outw; grind
  rw [sum_add, fsum_single] at key
  exact key

theorem score_eq_out {P : Mat N} (h : Presents S P) :
    score E U P = ∑ i, outw E U S i / ∑ k, S i k := by
  unfold score outw
  refine fsum_congr fun i => ?_
  rw [← sum_div]
  refine fsum_congr fun j => ?_
  unfold sel
  split
  · exact h.eq i j
  · grind

theorem outw_eq_zero {i : Fin N} (hi : U i ≠ true) : outw E U S i = 0 := by
  unfold outw
  rw [← sum_zero (List.finRange N)]
  exact fsum_congr fun j => by simp [sel, hi]

/-- One row of the barrier, after division. -/
theorem row_barrier (hE : Oriented E) {P : Mat N} (h : Presents S P) (hW : 0 < totw E U S)
    (i : Fin N) : outw E U S i / (∑ k, S i k) ≤ 1 - inw E U S i / totw E U S := by
  have hd := h.deg i
  have h1 := out_add_in_le_deg (U := U) hE h.symm h.nonneg i
  have h2 := out_add_in_le_tot (U := U) hE h.nonneg i
  have h3 := outw_nonneg (E := E) (U := U) h.nonneg i
  have h4 := inw_nonneg (E := E) (U := U) h.nonneg i
  have key := slack_identity (outw E U S i) (inw E U S i) (∑ k, S i k) (totw E U S)
  have e1 := Rat.mul_nonneg (a := (∑ k, S i k) - outw E U S i - inw E U S i)
    (b := totw E U S - inw E U S i) (by grind) (by grind)
  have e2 := Rat.mul_nonneg h4
    (b := totw E U S - outw E U S i - inw E U S i) (by grind)
  rw [div_le_iff' hd]
  generalize (∑ k, S i k) = d at *
  generalize outw E U S i = o at *
  generalize inw E U S i = b at *
  generalize totw E U S = W at *
  have : (1 - b / W) * d = (d * W - d * b) / W := by grind
  rw [this, le_div_iff' hW]
  grind

end

/-- An inward star inside `E` on `U`: every other vertex has an arrow to the centre `c` carrying
its whole row. -/
def InStar (E : Rel N) (U : VSet N) (P : Mat N) (c : Fin N) : Prop :=
  U c = true ∧ ∀ i, U i = true → i ≠ c → E i c = true ∧ P i c = 1

section
variable {E : Rel N} {U : VSet N} {S : Mat N}

theorem inw_eq_zero {i : Fin N} (hi : U i ≠ true) : inw E U S i = 0 := by
  unfold inw
  exact (fsum_congr fun j => by simp [sel, hi]).trans (sum_zero _)

theorem card_pos {U : VSet N} (h : ∃ i, U i = true) : (1 : Rat) ≤ card U := by
  obtain ⟨i, hi⟩ := h
  rw [card_eq]
  have := le_fsum (f := fun i => if U i then (1 : Rat) else 0) (fun j => by split <;> decide) i
  simpa [hi] using this

/-- The upper estimate obtained by adding the row bounds. -/
theorem sum_row_bounds (hW : 0 < totw E U S) :
    ∑ i, (if U i then 1 - inw E U S i / totw E U S else 0) = (card U : Rat) - 1 := by
  have e : ∑ i, (if U i then 1 - inw E U S i / totw E U S else 0) =
      ∑ i, ((if U i then (1 : Rat) else 0) - inw E U S i / totw E U S) :=
    fsum_congr fun i => by
      by_cases hi : U i = true
      · simp [hi]
      · simp only [hi, inw_eq_zero hi]; grind
  rw [e, sum_sub, sum_div, sum_inw, card_eq]
  grind

theorem score_eq_zero {P : Mat N} (h : Presents S P) (hW : ¬ 0 < totw E U S) :
    score E U P = 0 := by
  rw [score_eq_out h]
  have hn : ∀ i, 0 ≤ outw E U S i := outw_nonneg h.nonneg
  have h0 : totw E U S = 0 := by
    have : 0 ≤ totw E U S := fsum_nonneg hn
    grind
  refine (fsum_congr fun i => ?_).trans (sum_zero _)
  rw [fsum_eq_zero hn h0 i]; grind

/-- **The oriented-subgraph barrier.** For a reversible matrix, the arrows of any oriented graph
on a nonempty vertex set `U` carry total weight at most `|U| - 1`. -/
theorem reversible_score_le {P : Mat N} (h : Presents S P) (hE : Oriented E)
    (hU : ∃ i, U i = true) : score E U P ≤ (card U : Rat) - 1 := by
  by_cases hW : 0 < totw E U S
  · rw [score_eq_out h, ← sum_row_bounds hW]
    refine fsum_le fun i => ?_
    by_cases hi : U i = true
    · simp only [hi, ite_true]; exact row_barrier hE h hW i
    · simp only [hi]; rw [outw_eq_zero hi]; grind
  · rw [score_eq_zero h hW]
    have := card_pos hU; grind

/-- A set of three or more vertices has a member outside any given pair. -/
theorem exists_third (h : 3 ≤ card U) (a b : Fin N) : ∃ l, U l = true ∧ l ≠ a ∧ l ≠ b := by
  apply Classical.byContradiction
  intro hc
  have h3 : (3 : Rat) ≤ card U := by exact_mod_cast h
  have : (card U : Rat) ≤ ∑ i, ((if i = a then 1 else 0) + if i = b then 1 else 0) := by
    rw [card_eq]
    refine fsum_le fun i => ?_
    by_cases hi : U i = true
    · simp only [hi, ite_true]
      by_cases ha : i = a
      · simp only [ha, ite_true]; split <;> grind
      · by_cases hb : i = b
        · simp only [hb, ite_true]; split <;> grind
        · exact absurd ⟨i, hi, ha, hb⟩ hc
    · simp only [hi]; split <;> split <;> grind
  rw [sum_add, fsum_single a fun _ => 1, fsum_single b fun _ => 1] at this
  grind

theorem sel_pos {i j : Fin N} (h : 0 < sel E U S i j) :
    U i = true ∧ U j = true ∧ E i j = true ∧ 0 < S i j := by
  unfold sel at h
  split at h
  · next hc => simp only [Bool.and_eq_true] at hc; exact ⟨hc.1.1, hc.1.2, hc.2, h⟩
  · grind

/-- **Equality forces an inward star.** On three or more vertices the barrier is attained only if
some vertex `c` of `U` receives an arrow of weight one from every other vertex of `U`. -/
theorem inStar_of_score_eq {P : Mat N} (h : Presents S P) (hE : Oriented E) (h3 : 3 ≤ card U)
    (he : score E U P = (card U : Rat) - 1) : ∃ c, InStar E U P c := by
  have h3' : (3 : Rat) ≤ card U := by exact_mod_cast h3
  by_cases hW : 0 < totw E U S
  case neg => rw [score_eq_zero h hW] at he; grind
  have hz : ∀ i, U i = true →
      ((∑ k, S i k) - outw E U S i - inw E U S i) * (totw E U S - inw E U S i) = 0 ∧
      inw E U S i * (totw E U S - outw E U S i - inw E U S i) = 0 := by
    intro i hi
    have ht := sum_eq_forall (l := List.finRange N) (f := fun i => outw E U S i / ∑ k, S i k)
      (g := fun i => if U i then 1 - inw E U S i / totw E U S else 0) (fun i _ => by
        by_cases hi : U i = true
        · simp only [hi, ite_true]; exact row_barrier hE h hW i
        · simp only [hi]; rw [outw_eq_zero hi]; grind)
      (by rw [sum_row_bounds hW, ← score_eq_out h, he]; exact Rat.le_refl) i (mem_fin i)
    simp only [hi, ite_true] at ht
    have hd := h.deg i
    have h1 := out_add_in_le_deg (U := U) hE h.symm h.nonneg i
    have h2 := out_add_in_le_tot (U := U) hE h.nonneg i
    have h3 := outw_nonneg (E := E) (U := U) h.nonneg i
    have h4 := inw_nonneg (E := E) (U := U) h.nonneg i
    have key := slack_identity (outw E U S i) (inw E U S i) (∑ k, S i k) (totw E U S)
    have e1 := Rat.mul_nonneg (a := (∑ k, S i k) - outw E U S i - inw E U S i)
      (b := totw E U S - inw E U S i) (by grind) (by grind)
    have e2 := Rat.mul_nonneg h4
      (b := totw E U S - outw E U S i - inw E U S i) (by grind)
    generalize (∑ k, S i k) = d at *
    generalize outw E U S i = o at *
    generalize inw E U S i = b at *
    generalize totw E U S = W at *
    have : o * W = d * W - d * b := by grind
    grind
  obtain ⟨a, ha⟩ := exists_ne_of_fsum_pos hW
  obtain ⟨c, hac⟩ := exists_ne_of_fsum_pos ha
  have ⟨hUa, hUc, hEac, _⟩ := sel_pos hac
  -- a vertex receiving positive affinity meets every selected arrow
  have hub : ∀ v, 0 < inw E U S v → ∀ x y, 0 < sel E U S x y → x = v ∨ y = v := by
    intro v hv x y hxy
    apply Classical.byContradiction
    intro hc
    have hUv : U v = true := by
      apply Classical.byContradiction; intro hn; rw [inw_eq_zero hn] at hv; grind
    have h1 := out_add_in_add_le_tot (U := U) hE h.nonneg v x y (by grind) (by grind)
    have h2 := (hz v hUv).2
    rcases Rat.mul_eq_zero.1 h2 with h | h <;> grind
  have inpos : ∀ x y, 0 < sel E U S x y → 0 < inw E U S y := fun x y hxy =>
    Std.lt_of_lt_of_le hxy (le_fsum (fun j => sel_nonneg h.nonneg j y) x)
  have hc := hub c (inpos a c hac)
  have hneq : ∀ x y, 0 < sel E U S x y → x ≠ y := by
    intro x y hxy hxy'
    subst hxy'
    have := (sel_pos hxy).2.2.1
    rw [hE x x this] at this; exact absurd this (by decide)
  refine ⟨c, hUc, fun i hi hic => ?_⟩
  -- every other vertex receives nothing
  have hin : inw E U S i = 0 := by
    apply Classical.byContradiction
    intro hn
    have hpos : 0 < inw E U S i := by
      have := inw_nonneg (E := E) (U := U) h.nonneg i; grind
    obtain ⟨l, hl, hlc, hli⟩ := exists_third h3 c i
    have nol : ∀ x y, 0 < sel E U S x y → x ≠ l ∧ y ≠ l := by
      intro x y hxy
      have h1 := hc x y hxy
      have h2 := hub i hpos x y hxy
      grind
    have ol : outw E U S l = 0 := by
      apply Classical.byContradiction
      intro hn
      have : 0 < outw E U S l := by
        have := outw_nonneg (E := E) (U := U) h.nonneg l; grind
      obtain ⟨y, hy⟩ := exists_ne_of_fsum_pos this
      exact (nol l y hy).1 rfl
    have il : inw E U S l = 0 := by
      apply Classical.byContradiction
      intro hn
      have : 0 < inw E U S l := by
        have := inw_nonneg (E := E) (U := U) h.nonneg l; grind
      obtain ⟨y, hy⟩ := exists_ne_of_fsum_pos this
      exact (nol y l hy).2 rfl
    have h1 := (hz l hl).1
    rw [ol, il] at h1
    have hd := h.deg l
    rcases Rat.mul_eq_zero.1 h1 with h | h <;> grind
  have hod : outw E U S i = ∑ k, S i k := by
    have h1 := (hz i hi).1
    rw [hin] at h1
    rcases Rat.mul_eq_zero.1 h1 with h | h <;> grind
  -- all of the outgoing affinity goes to the centre
  have honly : outw E U S i = sel E U S i c := by
    rw [← fsum_single c (fun j => sel E U S i j)]
    refine fsum_congr fun j => ?_
    by_cases hj : j = c
    · simp [hj]
    · simp only [hj, ite_false]
      apply Classical.byContradiction
      intro hn
      have : 0 < sel E U S i j := by
        have := sel_nonneg (E := E) (U := U) h.nonneg i j; grind
      rcases hc i j this with h | h <;> grind
  have hd := h.deg i
  have hs : 0 < sel E U S i c := by grind
  have ⟨_, _, hEic, _⟩ := sel_pos hs
  refine ⟨hEic, ?_⟩
  have : sel E U S i c = S i c := by simp [sel, hi, hUc, hEic]
  rw [h.eq, ← this, ← honly, hod]
  exact Rat.mul_inv_cancel _ (by grind)

/-- Conversely an inward star attains the barrier. -/
theorem score_eq_of_inStar {P : Mat N} (h : Presents S P) (hE : Oriented E) {c : Fin N}
    (hc : InStar E U P c) : score E U P = (card U : Rat) - 1 := by
  have h1 := reversible_score_le h hE (U := U) ⟨c, hc.1⟩
  have h2 : (card U : Rat) - 1 ≤ score E U P := by
    have e : (card U : Rat) - 1 = ∑ i, ((if U i then 1 else 0) - if i = c then 1 else 0) := by
      rw [sum_sub, ← card_eq, fsum_single c fun _ => 1]
    rw [e]
    refine fsum_le fun i => ?_
    have hP := h.stoch.nonneg
    have hn : ∀ j, 0 ≤ (if U i && U j && E i j then P i j else 0) := fun j => by
      split
      · exact hP i j
      · exact Rat.le_refl
    by_cases hi : U i = true
    · by_cases hic : i = c
      · simp only [hic, ite_true]
        have := fsum_nonneg hn
        rw [hic] at this; simp only [hc.1] at this; grind
      · obtain ⟨h3, h4⟩ := hc.2 i hi hic
        have := le_fsum hn c
        simp only [hi, hc.1, h3, h4, Bool.and_self, ite_true] at this
        simp only [hi, hic, ite_true, ite_false]
        simp only [Bool.true_and]
        simp only [Bool.true_and] at this
        grind
    · have hic : i ≠ c := fun h => hi (h ▸ hc.1)
      have := fsum_nonneg hn
      simp only [hi, hic, ite_false]
      simp only [hi] at this
      grind
  grind

end

/-- An oriented graph without a vertex receiving arrows from all the others. -/
def NoCenter (E : Rel N) (U : VSet N) : Prop :=
  ∀ c, U c = true → ∃ i, U i = true ∧ i ≠ c ∧ E i c = false

/-- **The barrier on convex combinations.** -/
theorem conv_score_le {P : Mat N} (h : Conv Reversible P) {E : Rel N} {U : VSet N}
    (hE : Oriented E) (hU : ∃ i, U i = true) : score E U P ≤ (card U : Rat) - 1 := by
  obtain ⟨l, hl, h1, hP⟩ := h
  rw [score_linear E U l hP]
  have : (card U : Rat) - 1 = sum l fun x => x.1 * ((card U : Rat) - 1) := by
    rw [sum_mul_right, h1]; grind
  rw [this]
  refine sum_le fun x hx => ?_
  obtain ⟨hw, S, hS⟩ := hl x hx
  exact Rat.mul_le_mul_of_nonneg_left (reversible_score_le hS hE hU) hw

/-- **Strictness.** If no vertex of `U` receives arrows from all the others and `|U| ≥ 3`, the
barrier is strict for one reversible matrix and for every finite convex combination. Entries may be
zero. Only the row sums must be positive. -/
theorem conv_score_lt {P : Mat N} (h : Conv Reversible P) {E : Rel N} {U : VSet N}
    (hE : Oriented E) (h3 : 3 ≤ card U) (hc : NoCenter E U) :
    score E U P < (card U : Rat) - 1 := by
  obtain ⟨l, hl, h1, hP⟩ := h
  obtain ⟨u, hu, _, _⟩ : ∃ u, U u = true ∧ True ∧ True := by
    have h3' : (3 : Rat) ≤ card U := by exact_mod_cast h3
    rw [card_eq] at h3'
    obtain ⟨i, hi⟩ := exists_ne_of_fsum_pos (Std.lt_of_lt_of_le (by decide) h3')
    exact ⟨i, by by_cases h : U i = true <;> simp_all, trivial, trivial⟩
  have strict : ∀ Q, Reversible Q → score E U Q < (card U : Rat) - 1 := by
    intro Q ⟨S, hS⟩
    have h1 := reversible_score_le hS hE (U := U) ⟨u, hu⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨c, hc1, hc2⟩ := inStar_of_score_eq hS hE h3 (by grind)
    obtain ⟨i, hi, hic, hE'⟩ := hc c hc1
    have := (hc2 i hi hic).1
    simp_all
  rw [score_linear E U l hP]
  have e : (card U : Rat) - 1 = sum l fun x => x.1 * ((card U : Rat) - 1) := by
    rw [sum_mul_right, h1]; grind
  rw [e]
  refine sum_lt (fun x hx => ?_) ?_
  · exact Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (strict _ (hl x hx).2)) (hl x hx).1
  · apply Classical.byContradiction
    intro hn
    have : sum l (fun x => x.1) = 0 := (sum_congr fun x hx => by
      apply Classical.byContradiction
      intro h0
      have hw := (hl x hx).1
      exact hn ⟨x, hx, Rat.mul_lt_mul_of_pos_left (strict _ (hl x hx).2) (by grind)⟩).trans
        (sum_zero l)
    grind

/-! ## Closure -/

theorem le_of_forall_eps {x y K : Rat} (hK : 0 ≤ K) (h : ∀ ε : Rat, 0 < ε → x ≤ y + K * ε) :
    x ≤ y := by
  apply Classical.byContradiction
  intro hn
  have hd : 0 < x - y := by grind
  have hK1 : 0 < K + 1 := by grind
  have h1 := h ((x - y) / (K + 1)) (div_pos' hd hK1)
  have h2 : K * ((x - y) / (K + 1)) < x - y := by
    have e : K * ((x - y) / (K + 1)) = (x - y) - (x - y) / (K + 1) := by grind
    have := div_pos' hd hK1
    grind
  grind

theorem score_sub_le (E : Rel N) (U : VSet N) {P Q : Mat N} {ε : Rat} (hε : 0 < ε)
    (h : ∀ i j, P i j - Q i j ≤ ε) : score E U P ≤ score E U Q + (N * N : Rat) * ε := by
  have : score E U P ≤ ∑ i : Fin N, ∑ j : Fin N,
      ((if U i && U j && E i j then Q i j else 0) + ε) :=
    fsum_le fun i => fsum_le fun j => by
      have := h i j
      split <;> grind
  simp only [sum_add, fsum_const] at this
  unfold score at *; grind

theorem Cl.stoch {A : Mat N → Prop} (hA : ∀ Q, A Q → Stoch Q) {P : Mat N} (h : Cl A P) :
    Stoch P := by
  refine ⟨fun i j => le_of_forall_eps (K := 1) (by decide) fun ε hε => ?_, fun i => ?_⟩
  · obtain ⟨Q, hQ, hd⟩ := h ε hε
    have := (hA Q hQ).nonneg i j
    have := (hd i j).2
    grind
  · have hN : (0 : Rat) ≤ N := by exact_mod_cast Nat.zero_le N
    have h1 : ∑ j, P i j ≤ 1 := le_of_forall_eps hN fun ε hε => by
      obtain ⟨Q, hQ, hd⟩ := h ε hε
      rw [← (hA Q hQ).row i, ← fsum_const, ← sum_add]
      exact fsum_le fun j => by have := (hd i j).1; grind
    have h2 : 1 ≤ ∑ j, P i j := le_of_forall_eps hN fun ε hε => by
      obtain ⟨Q, hQ, hd⟩ := h ε hε
      rw [← (hA Q hQ).row i, ← fsum_const, ← sum_add]
      exact fsum_le fun j => by have := (hd i j).2; grind
    grind

/-- The oriented-subgraph polytope contains every finite mixture of reversible matrices. -/
theorem conv_subset_TN {P : Mat N} (h : Conv Reversible P) : TN P where
  stoch := h.stoch fun _ hQ => hQ.stoch
  le _ _ hE hU := conv_score_le h hE hU

theorem closure_TN {P : Mat N} (h : Cl TN P) : TN P where
  stoch := h.stoch fun _ hQ => hQ.stoch
  le E U hE hU := le_of_forall_eps (K := (N * N : Rat))
    (by exact_mod_cast Nat.zero_le (N * N)) fun ε hε => by
      obtain ⟨Q, hQ, hd⟩ := h ε hε
      have h1 := score_sub_le E U hε fun i j => (hd i j).1
      have h2 := hQ.le E U hE hU
      grind

/-- **Closure containment**: `cl(conv(R_N)) ⊆ T_N`. -/
theorem closure_subset_TN {P : Mat N} (h : Cl (Conv Reversible) P) : TN P :=
  closure_TN fun ε hε => let ⟨Q, hQ, hd⟩ := h ε hε; ⟨Q, conv_subset_TN hQ, hd⟩

/-! ## Directed cycles and strongly connected orientations -/

/-- The arrows of a closed walk. -/
def cycRel {k : Nat} (c : Fin k → Fin N) : Rel N := fun i j =>
  (List.finRange k).any fun a => decide (c a = i) && decide (c (nxt a) = j)

/-- The vertices of a closed walk. -/
def cycSet {k : Nat} (c : Fin k → Fin N) : VSet N := fun i =>
  (List.finRange k).any fun a => decide (c a = i)

theorem cycRel_iff {k : Nat} {c : Fin k → Fin N} {i j : Fin N} :
    cycRel c i j = true ↔ ∃ a, c a = i ∧ c (nxt a) = j := by
  simp [cycRel]

theorem cycSet_iff {k : Nat} {c : Fin k → Fin N} {i : Fin N} :
    cycSet c i = true ↔ ∃ a, c a = i := by
  simp [cycSet]

/-- Reindexing along an injective map. -/
theorem fsum_inj {k : Nat} {c : Fin k → Fin N} (hc : ∀ a b, c a = c b → a = b)
    (f : Fin N → Rat) : ∑ a, f (c a) = ∑ i, if cycSet c i then f i else 0 := by
  have e1 : ∑ a, f (c a) = ∑ a, ∑ i, if i = c a then f i else 0 :=
    fsum_congr fun a => (fsum_single (c a) f).symm
  rw [e1, sum_comm]
  refine fsum_congr fun i => ?_
  by_cases hi : cycSet c i = true
  · obtain ⟨a, ha⟩ := cycSet_iff.1 hi
    simp only [hi, ite_true]
    refine (fsum_congr fun b => ?_).trans (fsum_single a fun _ => f i)
    by_cases hb : b = a
    · simp [hb, ha]
    · have : i ≠ c b := fun h => hb (hc b a (by rw [ha, h]))
      simp [hb, this]
  · simp only [hi]
    refine (fsum_congr fun b => ?_).trans (sum_zero _)
    have : i ≠ c b := fun h => hi (cycSet_iff.2 ⟨b, h.symm⟩)
    simp [this]

theorem card_cycSet {k : Nat} {c : Fin k → Fin N} (hc : ∀ a b, c a = c b → a = b) :
    card (cycSet c) = k := by
  have h := fsum_inj hc fun _ => 1
  rw [← card_eq, fsum_const] at h
  have : (card (cycSet c) : Rat) = (k : Rat) := by grind
  exact_mod_cast this

theorem cycRel_oriented {k : Nat} (hk : 3 ≤ k) {c : Fin k → Fin N}
    (hc : ∀ a b, c a = c b → a = b) : Oriented (cycRel c) := by
  intro i j h
  obtain ⟨a, h1, h2⟩ := cycRel_iff.1 h
  apply Classical.byContradiction
  intro hn
  obtain ⟨b, h3, h4⟩ := cycRel_iff.1 (by simpa using hn)
  have e1 : b = nxt a := hc _ _ (h3.trans h2.symm)
  have e2 : nxt b = a := hc _ _ (h4.trans h1.symm)
  exact nxt_nxt_ne hk a (by rw [← e1, e2])

theorem score_cyc {k : Nat} {c : Fin k → Fin N} (hc : ∀ a b, c a = c b → a = b) (P : Mat N) :
    score (cycRel c) (cycSet c) P = ∑ a, P (c a) (c (nxt a)) := by
  have e : ∀ a, P (c a) (c (nxt a)) =
      ∑ j, if cycSet c (c a) && cycSet c j && cycRel c (c a) j then P (c a) j else 0 := by
    intro a
    rw [← fsum_single (c (nxt a)) (P (c a))]
    refine fsum_congr fun j => ?_
    by_cases hj : j = c (nxt a)
    · have h1 : cycSet c (c a) = true := cycSet_iff.2 ⟨a, rfl⟩
      have h2 : cycSet c j = true := cycSet_iff.2 ⟨nxt a, hj.symm⟩
      have h3 : cycRel c (c a) j = true := cycRel_iff.2 ⟨a, rfl, hj.symm⟩
      rw [h1, h2, h3]; simp [hj]
    · have h3 : cycRel c (c a) j = false := by
        apply Classical.byContradiction
        intro hn
        obtain ⟨b, h1, h2⟩ := cycRel_iff.1 (by simpa using hn)
        rw [hc b a h1] at h2; exact hj h2.symm
      simp [hj, h3]
  rw [fsum_congr e, fsum_inj hc fun i =>
    ∑ j, if cycSet c i && cycSet c j && cycRel c i j then P i j else 0]
  unfold score
  refine fsum_congr fun i => ?_
  by_cases hi : cycSet c i = true
  · simp only [hi, ite_true]
  · simp only [hi]
    refine ((fsum_congr fun j => ?_).trans (sum_zero _)).trans (by simp)
    simp

/-- `T_N ⊆ C_N`. -/
theorem TN_subset_CN {P : Mat N} (h : TN P) : CN P where
  stoch := h.stoch
  le k c hk hc := by
    have := h.le (cycRel c) (cycSet c) (cycRel_oriented hk hc)
      ⟨c ⟨0, by omega⟩, cycSet_iff.2 ⟨_, rfl⟩⟩
    rwa [score_cyc hc, card_cycSet hc] at this

theorem cyc_noCenter {k : Nat} (hk : 3 ≤ k) {c : Fin k → Fin N}
    (hc : ∀ a b, c a = c b → a = b) : NoCenter (cycRel c) (cycSet c) := by
  intro v hv
  obtain ⟨a, rfl⟩ := cycSet_iff.1 hv
  refine ⟨c (nxt a), cycSet_iff.2 ⟨_, rfl⟩, fun h => nxt_ne (by omega) a (hc _ _ h), ?_⟩
  exact cycRel_oriented hk hc _ _ (cycRel_iff.2 ⟨a, rfl, rfl⟩)

/-- **Strict cycle bound.** Every finite mixture of reversible matrices, with zeros allowed, puts
total weight strictly below `k - 1` on a directed cycle of length `k ≥ 3`. -/
theorem conv_cycle_lt {P : Mat N} (h : Conv Reversible P) {k : Nat} (hk : 3 ≤ k)
    {c : Fin k → Fin N} (hc : ∀ a b, c a = c b → a = b) :
    ∑ a, P (c a) (c (nxt a)) < (k : Rat) - 1 := by
  have := conv_score_lt h (cycRel_oriented hk hc) (by rw [card_cycSet hc]; exact hk)
    (cyc_noCenter hk hc)
  rwa [score_cyc hc, card_cycSet hc] at this

/-- `E` is strongly connected on `U`: no proper nonempty part of `U` is closed under arrows. -/
def Strong (E : Rel N) (U : VSet N) : Prop :=
  ∀ W : VSet N, (∀ i, W i = true → U i = true) → (∃ i, W i = true) →
    (∃ i, U i = true ∧ W i = false) → ∃ i j, W i = true ∧ U j = true ∧ W j = false ∧ E i j = true

theorem strong_noCenter {E : Rel N} {U : VSet N} (hE : Oriented E) (hs : Strong E U)
    (h3 : 3 ≤ card U) : NoCenter E U := by
  intro c hc
  obtain ⟨l, hl, hlc, _⟩ := exists_third h3 c c
  obtain ⟨i, j, h1, h2, h3, h4⟩ := hs (fun i => decide (i = c)) (by simp [hc]) ⟨c, by simp⟩
    ⟨l, hl, by simpa using hlc⟩
  have hi : i = c := by simpa using h1
  exact ⟨j, h2, by simpa using h3, hE _ _ (hi ▸ h4)⟩

/-- **Strict bound for strongly connected orientations**, in particular for strong tournaments. -/
theorem conv_strong_lt {P : Mat N} (h : Conv Reversible P) {E : Rel N} {U : VSet N}
    (hE : Oriented E) (h3 : 3 ≤ card U) (hs : Strong E U) :
    score E U P < (card U : Rat) - 1 :=
  conv_score_lt h hE h3 (strong_noCenter hE hs h3)

/-- Every pair of distinct vertices of `U` is joined. -/
def Tournament (E : Rel N) (U : VSet N) : Prop :=
  ∀ i j, U i = true → U j = true → i ≠ j → E i j = true ∨ E j i = true

/-- Extend an oriented graph by orienting the missing pairs upwards. -/
def complete (E : Rel N) : Rel N := fun i j => E i j || (!E j i && decide (i < j))

theorem complete_oriented {E : Rel N} (hE : Oriented E) : Oriented (complete E) := by
  intro i j h
  have h1 := hE i j
  have h2 := hE j i
  simp only [complete, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at *
  rcases h with h | ⟨h, h'⟩
  · exact ⟨h1 h, Or.inl (by simp [h])⟩
  · exact ⟨by simpa using h, Or.inr (by omega)⟩

theorem complete_tournament (E : Rel N) (U : VSet N) : Tournament (complete E) U := by
  intro i j _ _ hij
  simp only [complete, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have : i < j ∨ j < i := by omega
  by_cases h1 : E i j = true <;> by_cases h2 : E j i = true <;> simp_all

theorem score_mono {E F : Rel N} (U : VSet N) {P : Mat N} (hP : ∀ i j, 0 ≤ P i j)
    (h : ∀ i j, E i j = true → F i j = true) : score E U P ≤ score F U P :=
  fsum_le fun i => fsum_le fun j => by
    have h1 := h i j
    have h2 := hP i j
    by_cases hE : E i j = true
    · simp only [hE, h1 hE]; exact Rat.le_refl
    · simp only [hE, Bool.and_false]; split <;> grind

theorem card_lt {W U : VSet N} (h : ∀ i, W i = true → U i = true)
    (hs : ∃ i, U i = true ∧ W i = false) : card W < card U := by
  have : (card W : Rat) < card U := by
    rw [card_eq, card_eq]
    refine fsum_lt (fun i => ?_) ?_
    · have := h i
      by_cases hi : W i = true
      · simp [hi, this hi]
      · simp only [hi]; split <;> split <;> grind
    · obtain ⟨i, h1, h2⟩ := hs
      exact ⟨i, by simp [h1, h2]; decide⟩
  exact_mod_cast this

/-- A smaller test set plus one unit for every remaining tail. -/
theorem score_split {E : Rel N} {U W : VSet N} {P : Mat N} (hP : Stoch P)
    (hWU : ∀ i, W i = true → U i = true)
    (hcl : ∀ i j, W i = true → U j = true → W j = false → E i j = false) :
    score E U P ≤ score E W P + ((card U : Rat) - card W) := by
  rw [card_eq, card_eq, ← sum_sub]
  unfold score
  rw [← sum_add]
  refine fsum_le fun i => ?_
  by_cases hW : W i = true
  · have e : ∑ j, (if U i && U j && E i j then P i j else 0) =
        ∑ j, if W i && W j && E i j then P i j else 0 := fsum_congr fun j => by
      have h1 := hWU j
      have h2 := hcl i j hW
      by_cases h3 : W j = true
      · simp [hW, hWU i hW, h3, h1 h3]
      · by_cases h4 : U j = true
        · simp [h2 h4 (by simpa using h3)]
        · simp [h3, h4]
    rw [e]; simp only [hW, hWU i hW, ite_true]; grind
  · have h0 : ∑ j, (if W i && W j && E i j then P i j else 0) = 0 :=
      (fsum_congr fun j => by simp [hW]).trans (sum_zero _)
    rw [h0]
    by_cases hU : U i = true
    · simp only [hU, hW, ite_true]
      have : ∑ j, (if true && U j && E i j then P i j else 0) ≤ ∑ j, P i j :=
        fsum_le fun j => by
          have := hP.nonneg i j
          split <;> grind
      rw [hP.row i] at this
      grind
    · have h1 : ∑ j, (if U i && U j && E i j then P i j else 0) = 0 :=
        (fsum_congr fun j => by simp [hU]).trans (sum_zero _)
      rw [h1]; simp only [hU, hW]; grind

/-- **Strong tournaments suffice.** `T_N` is cut out by the stochastic conditions together with the
strongly connected tournaments on three or more vertices. -/
theorem TN_iff_strong {P : Mat N} : TN P ↔ Stoch P ∧ ∀ (E : Rel N) (U : VSet N), Oriented E →
    Tournament E U → Strong E U → 3 ≤ card U → score E U P ≤ (card U : Rat) - 1 := by
  constructor
  · intro h
    refine ⟨h.stoch, fun E U hE _ _ h3 => h.le E U hE ?_⟩
    obtain ⟨l, hl, _⟩ : ∃ l, U l = true ∧ True := by
      apply Classical.byContradiction
      intro hn
      have : card U = 0 := by
        unfold card
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        exact fun i _ h => hn ⟨i, h, trivial⟩
      omega
    exact ⟨l, hl⟩
  · intro ⟨hP, h⟩
    suffices H : ∀ (m : Nat) (E : Rel N) (U : VSet N), card U ≤ m → Oriented E →
        (∃ i, U i = true) → score E U P ≤ (card U : Rat) - 1 from
      ⟨hP, fun E U => H _ E U (Nat.le_refl _)⟩
    intro m
    induction m with
    | zero =>
      intro E U hm _ hU
      have h1 := card_pos hU
      have : card U = 0 := by omega
      rw [this] at h1; exact absurd h1 (by decide)
    | succ m ih =>
      intro E U hm hE hU
      refine Rat.le_trans (score_mono U hP.nonneg (F := complete E) fun i j h => by
        simp [complete, h]) ?_
      have hF := complete_oriented hE
      have hT := complete_tournament E U
      generalize complete E = F at *
      by_cases hs : Strong F U
      · by_cases h3 : 3 ≤ card U
        · exact h F U hF hT hs h3
        · -- a strong tournament with fewer than three vertices is a single vertex
          obtain ⟨u, hu⟩ := hU
          have huniq : ∀ v, U v = true → v = u := by
            intro v hv
            apply Classical.byContradiction
            intro hvu
            -- the head of the arrow between the two vertices has no way out
            have key : ∀ x y, U x = true → U y = true → x ≠ y → F x y = true → False := by
              intro x y hx hy hxy hxyF
              obtain ⟨i, j, h1, h2, h4, h5⟩ := hs (fun i => decide (i = y)) (by simp [hy])
                ⟨y, by simp⟩ ⟨x, hx, by simpa using hxy⟩
              have hi : i = y := by simpa using h1
              have hj : j ≠ y := by simpa using h4
              subst hi
              have hjx : j ≠ x := fun e => by
                subst e; rw [hF _ _ hxyF] at h5; exact absurd h5 (by decide)
              have : (3 : Rat) ≤ card U := by
                rw [card_eq]
                have : ∑ l, (((if l = x then (1 : Rat) else 0) + if l = i then 1 else 0) +
                    if l = j then 1 else 0) ≤ ∑ l, if U l then 1 else 0 :=
                  fsum_le fun l => by
                    by_cases e1 : l = x
                    · subst e1; simp only [hx, hxy, Ne.symm hjx, ite_true, ite_false]; grind
                    · by_cases e2 : l = i
                      · subst e2; simp only [hy, Ne.symm hj, e1, ite_true, ite_false]; grind
                      · by_cases e3 : l = j
                        · subst e3; simp only [h2, e1, e2, ite_true, ite_false]; grind
                        · simp only [e1, e2, e3, ite_false]; split <;> grind
                rw [sum_add, sum_add, fsum_single x fun _ => 1, fsum_single i fun _ => 1,
                  fsum_single j fun _ => 1] at this
                grind
              exact h3 (by exact_mod_cast this)
            rcases hT v u hv hu hvu with h | h
            · exact key v u hv hu hvu h
            · exact key u v hu hv (Ne.symm hvu) h
          have h1 := card_pos ⟨u, hu⟩
          have h0 : score F U P = 0 := by
            unfold score
            refine (fsum_congr fun i => (fsum_congr fun j => ?_).trans (sum_zero _)).trans
              (sum_zero _)
            split
            · next hc =>
              simp only [Bool.and_eq_true] at hc
              have e1 := huniq i hc.1.1
              have e2 := huniq j hc.1.2
              have := hF i j hc.2
              rw [e1, e2] at this hc
              rw [this] at hc; exact absurd hc.2 (by decide)
            · rfl
          rw [h0]; grind
      · -- split off a part that no arrow leaves
        have ⟨W, hW⟩ := Classical.not_forall.1 hs
        have ⟨hWU, hW⟩ := Classical.not_imp.1 hW
        have ⟨hWne, hW⟩ := Classical.not_imp.1 hW
        have ⟨hWp, hW⟩ := Classical.not_imp.1 hW
        have h1 := score_split (E := F) hP hWU fun i j hi hj hj' => by
          apply Classical.byContradiction
          intro hn
          exact hW ⟨i, j, hi, hj, hj', by simpa using hn⟩
        have h2 := ih F W (by have := card_lt hWU hWp; omega) hF hWne
        grind

end RevPolytope
