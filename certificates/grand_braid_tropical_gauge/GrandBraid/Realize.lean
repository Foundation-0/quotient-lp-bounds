import GrandBraid.CycleData

/-!
# Positive stochastic matrices with prescribed entries on a cycle

Positive forward and backward lists with equal products can be realized, after division by one
common scale, as the cycle entries of a strictly positive stochastic matrix in detailed balance.
The scale can be shared by any finite number of matrices.
-/

namespace GrandBraid

theorem fsum_zero (n : Nat) : fsum (fun _ : Fin n => (0 : Rat)) = 0 := by
  have := fsum_mul_left 0 fun _ : Fin n => (0 : Rat)
  simpa using this

theorem fsum_single : ∀ {n : Nat} (i : Fin n) (c : Rat),
    fsum (fun j => if i = j then c else 0) = c
  | 0, i, _ => i.elim0
  | n + 1, i, c => by
    rw [fsum_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · have : fsum (fun j : Fin n => if (0 : Fin (n + 1)) = j.succ then c else 0) = 0 := by
        refine Eq.trans (fsum_congr fun j => ?_) (fsum_zero n)
        simp [(Fin.succ_ne_zero j).symm]
      rw [this]; simp; grind
    · have : fsum (fun j : Fin n => if i.succ = j.succ then c else 0) = c := by
        refine Eq.trans (fsum_congr fun j => ?_) (fsum_single i c)
        simp [Fin.succ_inj]
      rw [this]; simp [Fin.succ_ne_zero]; grind

/-- A symmetric table with positive off-diagonal entries becomes, for every large enough scale `H`,
a positive stochastic matrix in detailed balance under prescribed weights `D`. -/
theorem complete_diagonal {n : Nat} (O : Mat n) (hs : Symm O) (hd : ∀ i, O i i = 0)
    (hO : ∀ i j, i ≠ j → 0 < O i j) (D : Fin n → Rat) (hD : ∀ i, 0 < D i) :
    ∃ H0 : Rat, 0 < H0 ∧ ∀ H, H0 ≤ H → ∃ P : Mat n, (∀ i j, 0 < P i j) ∧ Stoch P ∧ DB P ∧
      ∀ i j, i ≠ j → P i j = O i j / (D i * H) := by
  have O0 : ∀ i j, 0 ≤ O i j := fun i j => by
    by_cases h : i = j
    · subst h; rw [hd]; exact Rat.le_refl
    · exact Rat.le_of_lt (hO i j h)
  have row : ∀ i, 0 ≤ fsum (O i) := fun i => fsum_nonneg (O0 i)
  have quot : ∀ i, 0 ≤ fsum (O i) / D i := fun i => by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (row i) (Rat.le_of_lt (Rat.inv_pos.mpr (hD i)))
  refine ⟨fsum (fun i => fsum (O i) / D i) + 1, by have := fsum_nonneg quot; grind,
    fun H hH => ?_⟩
  have hH0 : 0 < H := by have := fsum_nonneg quot; grind
  have big : ∀ i, fsum (O i) < D i * H := fun i => by
    have h1 := le_fsum quot i
    have h2 := (Rat.div_lt_iff (hD i)).mp (show fsum (O i) / D i < H by grind)
    grind
  have pDH : ∀ i, 0 < D i * H := fun i => Rat.mul_pos (hD i) hH0
  let B : Mat n := fun i j => O i j + if i = j then D i * H - fsum (O i) else 0
  have Bpos : ∀ i j, 0 < B i j := fun i j => by
    by_cases h : i = j
    · subst h; have := big i; simp only [B, hd, ite_true]; grind
    · have := hO i j h; simp only [B, h, ite_false]; grind
  have Bsum : ∀ i, fsum (B i) = D i * H := fun i => by
    simp only [B]; rw [fsum_add, fsum_single]; grind
  have Bsymm : Symm B := fun i j => by
    by_cases h : i = j
    · rw [h]
    · simp only [B, h, Ne.symm h, ite_false, hs i j]
  have pos : ∀ i j, 0 < B i j / (D i * H) := fun i j => by
    rw [Rat.div_def]; exact Rat.mul_pos (Bpos i j) (Rat.inv_pos.mpr (pDH i))
  refine ⟨fun i j => B i j / (D i * H), pos, ⟨fun i j => Rat.le_of_lt (pos i j), fun i => ?_⟩,
    ⟨fun i => D i * H, pDH, fun i j => ?_⟩, fun i j h => ?_⟩
  · have e : (fun j => B i j / (D i * H)) = fun j => (D i * H)⁻¹ * B i j :=
      funext fun j => by rw [Rat.div_def, Rat.mul_comm]
    show fsum (fun j => B i j / (D i * H)) = 1
    rw [e, fsum_mul_left, Bsum]; exact Rat.inv_mul_cancel _ (by have := pDH i; grind)
  · have e : ∀ i j, D i * H * (B i j / (D i * H)) = B i j := fun i j => by
      rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by have := pDH i; grind)
    rw [e, e]; exact Bsymm i j
  · show B i j / (D i * H) = _
    congr 1; simp only [B, h, ite_false]; grind

theorem val_succ_cases {m : Nat} (i : Fin (m + 1)) :
    (i + 1).val = if i.val < m then i.val + 1 else 0 := by
  split
  · exact val_add_one i (by assumption)
  · have e : i = Fin.last m := by ext; simp; omega
    rw [e, last_add_one]; rfl

theorem succ_ne_self {m : Nat} (hm : 2 ≤ m) (i : Fin (m + 1)) : i ≠ i + 1 ∧ i ≠ i + 1 + 1 := by
  have h1 := val_succ_cases i
  have h2 := val_succ_cases (i + 1)
  constructor
  · intro e; have := congrArg Fin.val e; split at h1 <;> omega
  · intro e; have := congrArg Fin.val e; split at h1 <;> split at h2 <;> omega

/-- **Realization.** On a cycle of length `m + 1 ≥ 3`, positive lists with equal products are the
cycle entries, times `1 / H`, of a positive stochastic matrix in detailed balance. Every large
enough `H` works. -/
theorem realize_cycle {m : Nat} (hm : 2 ≤ m) (f r : Fin (m + 1) → Rat) (hf : ∀ i, 0 < f i)
    (hr : ∀ i, 0 < r i) (h : fprod f = fprod r) :
    ∃ H0 : Rat, 0 < H0 ∧ ∀ H, H0 ≤ H → ∃ P : Mat (m + 1), (∀ i j, 0 < P i j) ∧ Stoch P ∧ DB P ∧
      (∀ i, P i (i + 1) = f i / H) ∧ ∀ i, P (i + 1) i = r i / H := by
  obtain ⟨D, S, -, hD, hS, ef, er⟩ := multiplicative_inverse f r hf hr h
  let O : Mat (m + 1) := fun i j =>
    if i = j then 0 else if j = i + 1 then S i else if i = j + 1 then S j else 1
  have ne1 := fun i => (succ_ne_self hm i).1
  have ne2 := fun i => (succ_ne_self hm i).2
  have O1 : ∀ i, O i (i + 1) = S i := fun i => by simp [O, ne1 i]
  have O2 : ∀ i, O (i + 1) i = S i := fun i => by simp [O, (ne1 i).symm, ne2 i]
  have hs : Symm O := fun i j => by
    by_cases a : i = j
    · rw [a]
    · by_cases b : j = i + 1
      · rw [b, O1, O2]
      · by_cases c : i = j + 1
        · rw [c, O1, O2]
        · simp [O, a, Ne.symm a, b, c]
  obtain ⟨H0, p0, hH⟩ := complete_diagonal O hs (fun i => by simp [O]) (fun i j hij => by
    by_cases b : j = i + 1
    · rw [b, O1]; exact hS i
    · by_cases c : i = j + 1
      · rw [c, O2]; exact hS j
      · simp only [O, hij, b, c, ite_false]; decide) D hD
  refine ⟨H0, p0, fun H h => ?_⟩
  obtain ⟨P, h1, h2, h3, h4⟩ := hH H h
  have split : ∀ a b c : Rat, a / (b * c) = a / b / c := fun a b c => by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  refine ⟨P, h1, h2, h3, fun i => ?_, fun i => ?_⟩
  · rw [h4 _ _ (ne1 i), O1, split, ef]
  · rw [h4 _ _ (ne1 i).symm, O2, split, er]

end GrandBraid
