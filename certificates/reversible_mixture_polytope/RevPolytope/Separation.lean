import RevPolytope.AllNIntegrality

/-!
# Directed cycles are not enough from four vertices on

`T_N = C_N` holds exactly for `N ≤ 3`. For `N ≥ 4` one explicit stochastic matrix satisfies every
directed-cycle inequality, while a strong tournament on four of its vertices has score
`15/4 > 3`.
-/

namespace RevPolytope

variable {N : Nat}

/-! ## The separating matrix -/

/-- Four times the entries on the first four indices, padded by the identity. -/
def gapEntry : Nat → Nat → Rat
  | 0, 1 => 3 / 4
  | 0, 2 => 1 / 4
  | 1, 2 => 1 / 2
  | 1, 3 => 1 / 2
  | 2, 3 => 1
  | 3, 0 => 3 / 4
  | 3, 1 => 1 / 4
  | i, j => if 4 ≤ i ∧ i = j then 1 else 0

/-- The separating matrix, padded by the identity beyond the first four vertices. -/
def gapMat (N : Nat) : Mat N := fun i j => gapEntry i.val j.val

/-- The strong tournament `0→1, 0→2, 1→2, 1→3, 2→3, 3→0`. -/
def gapArrow : Nat → Nat → Bool
  | 0, 1 => true
  | 0, 2 => true
  | 1, 2 => true
  | 1, 3 => true
  | 2, 3 => true
  | 3, 0 => true
  | _, _ => false

/-- The tournament as a graph on `N` vertices. -/
def gapRel (N : Nat) : Rel N := fun i j => gapArrow i.val j.val

/-- The first four vertices. -/
def gapSet (N : Nat) : VSet N := fun i => decide (i.val < 4)

theorem gapEntry_range (i j : Nat) : 0 ≤ gapEntry i j ∧ gapEntry i j ≤ 1 := by
  unfold gapEntry; split <;> (try split) <;> decide +kernel

theorem gapEntry_ge {i j : Nat} (h : 4 ≤ i) : gapEntry i j = if i = j then 1 else 0 := by
  unfold gapEntry; split <;> first | omega | simp [h]

theorem gapEntry_small {i j : Nat} (h : i < 4) (hj : 4 ≤ j) : gapEntry i j = 0 := by
  unfold gapEntry; split <;> first | omega | (split <;> first | omega | rfl)

theorem gapArrow_zero {i j : Nat} (h : 4 ≤ i ∨ 4 ≤ j) : gapArrow i j = false := by
  unfold gapArrow; split <;> first | omega | rfl

/-- A sum whose terms vanish beyond index three. -/
theorem fsum_four (n : Nat) (g : Nat → Rat) (h : ∀ j, 4 ≤ j → g j = 0) :
    ∑ i : Fin (n + 4), g i.val = g 0 + g 1 + g 2 + g 3 := by
  have hz : ∑ i : Fin n, g (i.val + 4) = 0 :=
    (fsum_congr fun i => h _ (by omega)).trans (sum_zero _)
  rw [fsum_succ, fsum_succ, fsum_succ, fsum_succ]
  have e : ∑ i : Fin n, g (i.succ.succ.succ.succ).val = ∑ i : Fin n, g (i.val + 4) := rfl
  rw [e, hz]
  show g 0 + (g 1 + (g 2 + (g 3 + 0))) = _
  grind

theorem gapMat_stoch (n : Nat) : Stoch (gapMat (n + 4)) where
  nonneg i j := (gapEntry_range _ _).1
  row i := by
    by_cases hi : i.val < 4
    · show ∑ j : Fin (n + 4), gapEntry i.val j.val = 1
      rw [fsum_four n (gapEntry i.val) fun j hj => gapEntry_small hi hj]
      have h4 : ∀ a : Fin 4, gapEntry a.val 0 + gapEntry a.val 1 + gapEntry a.val 2 +
        gapEntry a.val 3 = 1 := by decide +kernel
      exact h4 ⟨i.val, hi⟩
    · have e : ∀ j : Fin (n + 4), gapMat (n + 4) i j = if i = j then 1 else 0 := fun j => by
        show gapEntry i.val j.val = _
        rw [gapEntry_ge (by omega)]; simp only [Fin.ext_iff]
      rw [fsum_congr e]; exact fsum_single' i fun _ => 1

/-- Three-cycles of the separating matrix have score at most two. -/
theorem gap_three : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
    gapEntry a.val b.val + (gapEntry b.val c.val + gapEntry c.val a.val) ≤ 2 := by decide +kernel

/-- Four-cycles of the separating matrix have score at most three. -/
theorem gap_four : ∀ a b c d : Fin 4, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d →
    gapEntry a.val b.val + (gapEntry b.val c.val + (gapEntry c.val d.val + gapEntry d.val a.val))
      ≤ 3 := by decide +kernel

/-- The separating matrix satisfies every directed-cycle inequality. -/
theorem gapMat_CN (n : Nat) : CN (gapMat (n + 4)) where
  stoch := gapMat_stoch n
  le k c hk hc := by
    by_cases hbig : ∃ a, 4 ≤ (c a).val
    · -- a padded vertex contributes nothing
      obtain ⟨a, ha⟩ := hbig
      have hne : c a ≠ c (nxt a) := fun h => nxt_ne (by omega) a (hc _ _ h).symm
      have h0 : gapMat (n + 4) (c a) (c (nxt a)) = 0 := by
        show gapEntry _ _ = 0
        rw [gapEntry_ge ha]
        simp only [ite_eq_right_iff]
        intro h; exact absurd (Fin.ext h) hne
      have hle : ∑ b, gapMat (n + 4) (c b) (c (nxt b)) ≤ ∑ b, (1 - if b = a then 1 else 0) := by
        refine fsum_le fun b => ?_
        by_cases hb : b = a
        · subst hb; rw [h0]; simp only [ite_true]; decide +kernel
        · simp only [hb, ite_false]
          have := (gapEntry_range (c b).val (c (nxt b)).val).2
          show gapEntry _ _ ≤ _; grind
      rw [sum_sub, fsum_const, fsum_single a fun _ => 1] at hle
      grind
    · have hsm : ∀ a, (c a).val < 4 := fun a => by
        exact Nat.lt_of_not_le fun h => hbig ⟨a, h⟩
      have hk4 : k ≤ 4 := by
        have hnd : ((List.finRange k).map fun a => (⟨(c a).val, hsm a⟩ : Fin 4)).Nodup :=
          List.Pairwise.map _ (fun a b hab h => hab (hc _ _ (Fin.ext (Fin.mk.inj h))))
            (List.nodup_finRange k)
        have := nodup_length_le hnd; simpa using this
      have hd : ∀ a b, a ≠ b → (⟨(c a).val, hsm a⟩ : Fin 4) ≠ ⟨(c b).val, hsm b⟩ :=
        fun a b hab h => hab (hc _ _ (Fin.ext (Fin.mk.inj h)))
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
      · have := gap_three ⟨_, hsm 0⟩ ⟨_, hsm 1⟩ ⟨_, hsm 2⟩ (hd 0 1 (by decide))
          (hd 1 2 (by decide)) (hd 0 2 (by decide))
        rw [fsum_succ, fsum_succ, fsum_succ]
        show gapEntry (c 0).val (c 1).val + (gapEntry (c 1).val (c 2).val +
          (gapEntry (c 2).val (c 0).val + 0)) ≤ (3 : Rat) - 1
        grind
      · have := gap_four ⟨_, hsm 0⟩ ⟨_, hsm 1⟩ ⟨_, hsm 2⟩ ⟨_, hsm 3⟩ ⟨hd 0 1 (by decide),
          hd 1 2 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 1 3 (by decide),
          hd 2 3 (by decide)⟩
        rw [fsum_succ, fsum_succ, fsum_succ, fsum_succ]
        show gapEntry (c 0).val (c 1).val + (gapEntry (c 1).val (c 2).val +
          (gapEntry (c 2).val (c 3).val + (gapEntry (c 3).val (c 0).val + 0))) ≤ (4 : Rat) - 1
        grind

theorem gapRel_oriented (N : Nat) : Oriented (gapRel N) := by
  intro i j h
  by_cases hi : 4 ≤ i.val
  · exact gapArrow_zero (Or.inr hi)
  · by_cases hj : 4 ≤ j.val
    · exact gapArrow_zero (Or.inl hj)
    · have key : ∀ a b : Fin 4, gapArrow a.val b.val = true → gapArrow b.val a.val = false := by
        decide
      exact key ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ h

theorem card_gapSet (n : Nat) : (card (gapSet (n + 4)) : Rat) = 4 := by
  rw [card_eq]
  have := fsum_four n (fun j => if decide (j < 4) = true then (1 : Rat) else 0)
    (fun j hj => by simp; omega)
  exact this.trans (by decide +kernel)

/-- The four-vertex tournament has score `15/4`. -/
theorem gap_score (n : Nat) :
    score (gapRel (n + 4)) (gapSet (n + 4)) (gapMat (n + 4)) = 15 / 4 := by
  let g : Nat → Nat → Rat := fun i j => if gapArrow i j then gapEntry i j else 0
  have e : ∀ i j : Fin (n + 4), (if gapSet (n + 4) i && gapSet (n + 4) j && gapRel (n + 4) i j then
      gapMat (n + 4) i j else 0) = g i.val j.val := fun i j => by
    show _ = if gapArrow i.val j.val then gapEntry i.val j.val else 0
    by_cases h : gapArrow i.val j.val = true
    · have h1 : ¬ (4 ≤ i.val ∨ 4 ≤ j.val) := fun hh => by simp [gapArrow_zero hh] at h
      have h2 : gapSet (n + 4) i = true := by simp only [gapSet, decide_eq_true_eq]; omega
      have h3 : gapSet (n + 4) j = true := by simp only [gapSet, decide_eq_true_eq]; omega
      have h4 : gapRel (n + 4) i j = true := h
      simp only [h, h2, h3, h4, Bool.and_self, ite_true]; rfl
    · have h4 : ¬ gapRel (n + 4) i j = true := h
      simp only [h, h4, Bool.and_false, ite_false, Bool.false_eq_true]
  have hz : ∀ i j, 4 ≤ i ∨ 4 ≤ j → g i j = 0 := fun i j h => by
    show (if gapArrow i j then gapEntry i j else 0) = 0
    rw [gapArrow_zero h]; rfl
  unfold score
  rw [fsum_congr fun i => (fsum_congr (e i)).trans
    (fsum_four n (g i.val) fun j hj => hz _ _ (Or.inr hj))]
  rw [fsum_four n (fun i => g i 0 + g i 1 + g i 2 + g i 3) fun i hi => by
    simp only [hz i _ (Or.inl hi)]; decide +kernel]
  decide +kernel

/-- The separating matrix violates the four-vertex tournament inequality. -/
theorem gapMat_not_TN (n : Nat) : ¬ TN (gapMat (n + 4)) := by
  intro h
  have := h.le _ (gapSet (n + 4)) (gapRel_oriented _) ⟨⟨0, by omega⟩, by simp [gapSet]⟩
  rw [gap_score, card_gapSet] at this
  exact absurd this (by decide +kernel)

/-- **Separation.** For every `N ≥ 4` the inclusion `T_N ⊆ C_N` is strict. -/
theorem TN_ssubset_CN (hN : 4 ≤ N) : (∀ P : Mat N, TN P → CN P) ∧ ∃ P : Mat N, CN P ∧ ¬ TN P := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
  exact ⟨fun _ => TN_subset_CN, gapMat (n + 4), gapMat_CN n, gapMat_not_TN n⟩

/-! ## Up to three vertices -/

theorem card_le (U : VSet N) : card U ≤ N := by
  have := List.length_filter_le U (List.finRange N); simpa [card] using this

theorem card_full_of_ge {U : VSet N} (h : N ≤ card U) (i : Fin N) : U i = true := by
  have h1 : U = full N := eq_of_sub_card (fun _ _ => rfl) (by
    have := card_le (full N); omega)
  rw [h1]; rfl

/-- The reflection `0, 1, 2 ↦ 0, 2, 1`, which lists the second directed triangle. -/
def flip3 (i : Fin 3) : Fin 3 := ⟨(3 - i.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem flip3_inj : ∀ a b : Fin 3, flip3 a = flip3 b → a = b := by decide

/-- On three vertices the two directed triangles imply every oriented inequality. -/
theorem CN_three {P : Mat 3} (h : CN P) : TN P := by
  refine TN_iff_strong.2 ⟨h.stoch, fun E U hE hT _ h3 => ?_⟩
  have hU := card_full_of_ge (N := 3) h3
  have hc : (card U : Rat) = 3 := by
    have := card_le U
    exact_mod_cast (show card U = 3 by omega)
  have c1 := h.le 3 id (by omega) fun _ _ h => h
  have c2 := h.le 3 flip3 (by omega) flip3_inj
  have r := h.stoch.row
  have r0 := r 0; have r1 := r 1; have r2 := r 2
  have p := h.stoch.nonneg
  have p00 := p 0 0; have p01 := p 0 1; have p02 := p 0 2
  have p10 := p 1 0; have p11 := p 1 1; have p12 := p 1 2
  have p20 := p 2 0; have p21 := p 2 1; have p22 := p 2 2
  have ex : ∀ f : Fin 3 → Rat, ∑ i, f i = f 0 + (f 1 + (f 2 + 0)) := fun f => by
    rw [fsum_succ, fsum_succ, fsum_succ]; rfl
  rw [ex] at c1 c2 r0 r1 r2
  have c1' : P 0 1 + (P 1 2 + (P 2 0 + 0)) ≤ (3 : Rat) - 1 := c1
  have c2' : P 0 2 + (P 2 1 + (P 1 0 + 0)) ≤ (3 : Rat) - 1 := c2
  have loop : ∀ i, E i i = false := fun i => by
    cases h : E i i
    · rfl
    · exact h.symm.trans (hE i i h)
  have t : ∀ i j, i ≠ j → (E i j = true ∧ E j i = false) ∨ (E i j = false ∧ E j i = true) :=
    fun i j hij => by
      rcases hT i j (hU i) (hU j) hij with h | h
      · exact Or.inl ⟨h, hE _ _ h⟩
      · exact Or.inr ⟨hE _ _ h, h⟩
  rw [hc]
  unfold score
  simp only [ex, hU, loop, Bool.true_and, Bool.false_eq_true, ite_false]
  rcases t 0 1 (by decide) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases t 1 2 (by decide) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases t 0 2 (by decide) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
    simp only [a1, a2, b1, b2, d1, d2, ite_true, ite_false, Bool.false_eq_true] <;> grind

/-- **Three vertices or fewer.** The directed-cycle polytope equals the oriented-subgraph polytope
exactly when `N ≤ 3`. -/
theorem CN_eq_TN_iff : (∀ P : Mat N, CN P ↔ TN P) ↔ N ≤ 3 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hN
    obtain ⟨_, P, h1, h2⟩ := TN_ssubset_CN (N := N) (by omega)
    exact h2 ((h P).1 h1)
  · intro hN P
    refine ⟨fun h => ?_, TN_subset_CN⟩
    by_cases h3 : N = 3
    · subst h3; exact CN_three h
    · exact TN_iff_strong.2 ⟨h.stoch, fun E U _ _ _ hU => by have := card_le U; omega⟩

/-- On three vertices all four descriptions agree: `F_3 = cl(conv(R_3)) = T_3 = C_3`. -/
theorem three_vertices (P : Mat 3) :
    (FN P ↔ Cl (Conv Reversible) P) ∧ (Cl (Conv Reversible) P ↔ TN P) ∧ (TN P ↔ CN P) :=
  ⟨(reversible_mixture_polytope 3 P).1, (reversible_mixture_polytope 3 P).2,
    TN_subset_CN, CN_three⟩

end RevPolytope
