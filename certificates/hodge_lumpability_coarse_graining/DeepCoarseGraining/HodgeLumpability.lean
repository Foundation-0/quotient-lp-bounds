import DeepCoarseGraining.WeightedHilbert

/-!
# Lumpability defects through the reversible/curl split

A partition of `Fin N` into `M` blocks is a surjective map `c : Fin N → Fin M`. All identities hold
for every square matrix `P`, stochastic or not, and every positive weight `p`.
-/

namespace DeepCoarseGraining
open Mat

variable {N M : Nat}

/-- Every block is nonempty. -/
def Onto (c : Fin N → Fin M) : Prop := ∀ a, ∃ i, c i = a

/-- Block weights: `bar p c a` is the sum of `p i` over the block `a`. -/
def bar (p : Fin N → Rat) (c : Fin N → Fin M) : Fin M → Rat :=
  fun a => fsum N fun i => if c i = a then p i else 0

/-- Block indicator matrix, `M` rows. -/
def aggU (c : Fin N → Fin M) : Mat M N := fun a i => if c i = a then 1 else 0

/-- Lift of a function on blocks to a function on states, the transpose of `aggU`. -/
def lift (c : Fin N → Fin M) : Mat N M := fun i a => aggU c a i

/-- Conditional averaging over blocks. -/
def avg (p : Fin N → Rat) (c : Fin N → Fin M) : Mat M N :=
  fun a i => (bar p c a)⁻¹ * (aggU c a i * p i)

/-- Projection onto block-constant functions. -/
def projQ (p : Fin N → Rat) (c : Fin N → Fin M) : Mat N N := lift c ⬝ avg p c

/-- Complementary projection. -/
def projPerp (p : Fin N → Rat) (c : Fin N → Fin M) : Mat N N := one N - projQ p c

/-- Quotient chain. -/
def quot (p : Fin N → Rat) (c : Fin N → Fin M) (P : Mat N N) : Mat M M := avg p c ⬝ P ⬝ lift c

/-- Forward defect. -/
def Lfwd (p : Fin N → Rat) (c : Fin N → Fin M) (P : Mat N N) : Mat N M :=
  projPerp p c ⬝ P ⬝ lift c

/-- Backward defect. -/
def Lbwd (p : Fin N → Rat) (c : Fin N → Fin M) (P : Mat N N) : Mat M N :=
  avg p c ⬝ P ⬝ projPerp p c

/-- Cross-block leakage of a matrix. -/
def leak (p : Fin N → Rat) (c : Fin N → Fin M) (X : Mat N N) : Mat N N :=
  projPerp p c ⬝ X ⬝ projQ p c

/-- Leakage of the reversible part. -/
def leakA (p : Fin N → Rat) (c : Fin N → Fin M) (P : Mat N N) : Mat N N := leak p c (revPart p P)

/-- Leakage of the curl part. -/
def leakB (p : Fin N → Rat) (c : Fin N → Fin M) (P : Mat N N) : Mat N N := leak p c (curlPart p P)

/-- `t`-step defect: aggregate after `t` fine steps, minus `t` quotient steps. -/
def defect (p : Fin N → Rat) (c : Fin N → Fin M) (P : Mat N N) (t : Nat) : Mat M M :=
  avg p c ⬝ pow P t ⬝ lift c - pow (quot p c P) t

/-! ## Projections -/

theorem bar_pos {p : Fin N → Rat} {c : Fin N → Fin M} (hp : Pos p) (hc : Onto c) :
    Pos (bar p c) := by
  intro a
  obtain ⟨i, hi⟩ := hc a
  have h := fsum_term_le (f := fun i => if c i = a then p i else 0)
    (fun i => by have := hp i; split <;> grind) i
  have := hp i
  simp only [hi, ite_true] at h
  simp only [bar]; grind

theorem avg_eq_adj (p : Fin N → Rat) (c : Fin N → Fin M) :
    avg p c = adj p (bar p c) (lift c) := by
  apply Mat.ext; intro a i; simp only [avg, adj, lift]; grind

theorem adj_avg {p : Fin N → Rat} {c : Fin N → Fin M} (hp : Pos p) (hc : Onto c) :
    adj (bar p c) p (avg p c) = lift c := by
  rw [avg_eq_adj, adj_adj hp (bar_pos hp hc)]

/-- Averaging undoes lifting. -/
theorem avg_lift {p : Fin N → Rat} {c : Fin N → Fin M} (hp : Pos p) (hc : Onto c) :
    avg p c ⬝ lift c = one M := by
  apply Mat.ext; intro a b
  have hb := bar_pos hp hc a
  simp only [mul, avg, lift, aggU, one]
  by_cases h : a = b
  · subst h
    have : fsum N (fun i => (bar p c a)⁻¹ * ((if c i = a then 1 else 0) * p i) *
        (if c i = a then 1 else 0)) = (bar p c a)⁻¹ * bar p c a := by
      rw [bar, ← fsum_mul_left]
      exact fsum_congr fun i => by split <;> grind
    simp only [ite_true]; rw [this]; grind
  · simp only [h, ite_false]
    refine Eq.trans (fsum_congr fun i => ?_) (fsum_zero N)
    · by_cases h1 : c i = a
      · have : ¬ c i = b := fun e => h (h1.symm.trans e)
        simp only [this, ite_false]; grind
      · simp only [h1, ite_false]; grind

section Algebra
variable {p : Fin N → Rat} {c : Fin N → Fin M}

theorem projQ_idem (hp : Pos p) (hc : Onto c) : projQ p c ⬝ projQ p c = projQ p c := by
  rw [projQ, Mat.mul_assoc, ← Mat.mul_assoc (avg p c), avg_lift hp hc, one_mul]

theorem projQ_selfAdjoint (hp : Pos p) (hc : Onto c) : adj p p (projQ p c) = projQ p c := by
  rw [projQ, adj_mul (bar_pos hp hc), adj_avg hp hc, ← avg_eq_adj]

theorem projPerp_idem (hp : Pos p) (hc : Onto c) :
    projPerp p c ⬝ projPerp p c = projPerp p c := by
  simp only [projPerp, sub_mul, mul_sub, one_mul, mul_one, projQ_idem hp hc]
  apply Mat.ext; intro i j; simp only [sub_apply]; grind

theorem projPerp_selfAdjoint (hp : Pos p) (hc : Onto c) :
    adj p p (projPerp p c) = projPerp p c := by
  rw [projPerp, adj_sub, adj_one hp, projQ_selfAdjoint hp hc]

theorem projQ_lift (hp : Pos p) (hc : Onto c) : projQ p c ⬝ lift c = lift c := by
  rw [projQ, Mat.mul_assoc, avg_lift hp hc, mul_one]

theorem avg_projQ (hp : Pos p) (hc : Onto c) : avg p c ⬝ projQ p c = avg p c := by
  rw [projQ, ← Mat.mul_assoc, avg_lift hp hc, one_mul]

theorem sub_self (X : Mat N M) : X - X = 0 := by
  apply Mat.ext; intro i j; simp only [sub_apply, zero_apply]; grind

theorem projPerp_lift (hp : Pos p) (hc : Onto c) : projPerp p c ⬝ lift c = 0 := by
  rw [projPerp, sub_mul, one_mul, projQ_lift hp hc, sub_self]

theorem avg_projPerp (hp : Pos p) (hc : Onto c) : avg p c ⬝ projPerp p c = 0 := by
  rw [projPerp, mul_sub, mul_one, avg_projQ hp hc, sub_self]

/-- The adjoint of the quotient is the quotient of the adjoint. -/
theorem adj_quot (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    adj (bar p c) (bar p c) (quot p c P) = quot p c (adj p p P) := by
  rw [quot, adj_mul hp, adj_mul hp, adj_avg hp hc, ← avg_eq_adj, quot, Mat.mul_assoc]

/-! ## The two-step defect -/

theorem defect_two (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    defect p c P 2 = Lbwd p c P ⬝ Lfwd p c P := by
  have h : Lbwd p c P ⬝ Lfwd p c P = avg p c ⬝ P ⬝ (projPerp p c ⬝ projPerp p c) ⬝ P ⬝ lift c := by
    simp only [Lbwd, Lfwd, Mat.mul_assoc]
  rw [h, projPerp_idem hp hc]
  simp only [defect, pow, quot, projPerp, projQ, mul_sub, sub_mul, mul_one, Mat.mul_assoc]

/-- Off-diagonal block, forward. -/
theorem leak_split (P : Mat N N) :
    projPerp p c ⬝ P ⬝ projQ p c = leakA p c P + leakB p c P := by
  simp only [leakA, leakB, leak]
  rw [← add_mul, ← mul_add, ← hodge_split]

/-- Off-diagonal block, backward. -/
theorem leak_split_bwd (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    projQ p c ⬝ P ⬝ projPerp p c = adj p p (leakA p c P) - adj p p (leakB p c P) := by
  simp only [leakA, leakB, leak]
  rw [← adj_sub, ← sub_mul, ← mul_sub, ← hodge_split_adj, adj_mul hp, adj_mul hp,
    projQ_selfAdjoint hp hc, projPerp_selfAdjoint hp hc, adj_adj hp hp, Mat.mul_assoc]

/-- **Block identity.** The lifted two-step defect splits into a self-adjoint part `A*A - B*B` and
a skew-adjoint part `A*B - B*A`. -/
theorem hodge_block (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    lift c ⬝ defect p c P 2 ⬝ avg p c =
      (adj p p (leakA p c P) ⬝ leakA p c P - adj p p (leakB p c P) ⬝ leakB p c P) +
      (adj p p (leakA p c P) ⬝ leakB p c P - adj p p (leakB p c P) ⬝ leakA p c P) := by
  have h : lift c ⬝ defect p c P 2 ⬝ avg p c =
      (projQ p c ⬝ P ⬝ projPerp p c) ⬝ (projPerp p c ⬝ P ⬝ projQ p c) := by
    rw [defect_two hp hc]; simp only [Lbwd, Lfwd, projQ, Mat.mul_assoc]
  rw [h, leak_split, leak_split_bwd hp hc]
  simp only [mul_add, sub_mul]
  apply Mat.ext; intro i j; simp only [add_apply, sub_apply]; grind

theorem hodge_block_parts (hp : Pos p) (P : Mat N N) :
    adj p p (adj p p (leakA p c P) ⬝ leakA p c P - adj p p (leakB p c P) ⬝ leakB p c P) =
      adj p p (leakA p c P) ⬝ leakA p c P - adj p p (leakB p c P) ⬝ leakB p c P ∧
    adj p p (adj p p (leakA p c P) ⬝ leakB p c P - adj p p (leakB p c P) ⬝ leakA p c P) =
      -(adj p p (leakA p c P) ⬝ leakB p c P - adj p p (leakB p c P) ⬝ leakA p c P) := by
  constructor <;> simp only [adj_sub, adj_mul hp, adj_adj hp hp]
  apply Mat.ext; intro i j; simp only [sub_apply, neg_apply]; grind

theorem tr_lift_avg (hp : Pos p) (hc : Onto c) (X : Mat M M) :
    tr (lift c ⬝ X ⬝ avg p c) = tr X := by
  rw [tr_mul_comm, ← Mat.mul_assoc, avg_lift hp hc, one_mul]

/-- **Signed trace law.** -/
theorem trace_law (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    tr (defect p c P 2) = hsq p p (leakA p c P) - hsq p p (leakB p c P) := by
  rw [← tr_lift_avg hp hc, hodge_block hp hc, tr_add, tr_sub, tr_sub]
  simp only [← hs_eq_tr, hsq]
  rw [hs_symm p p (leakB p c P) (leakA p c P)]; grind

/-! ## Norms of the defects -/

theorem hsq_Lfwd (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    hsq p (bar p c) (Lfwd p c P) = hsq p p (leakA p c P + leakB p c P) := by
  rw [← leak_split]
  have h : projPerp p c ⬝ P ⬝ projQ p c = Lfwd p c P ⬝ avg p c := by
    simp only [Lfwd, projQ, Mat.mul_assoc]
  simp only [hsq]
  rw [h, hs_eq_tr, hs_eq_tr, adj_mul (bar_pos hp hc), adj_avg hp hc, ← Mat.mul_assoc,
    Mat.mul_assoc (lift c), tr_lift_avg hp hc]

theorem hsq_Lbwd (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    hsq (bar p c) p (Lbwd p c P) = hsq p p (leakA p c P - leakB p c P) := by
  rw [← hsq_adj hp hp (leakA p c P - leakB p c P), adj_sub, ← leak_split_bwd hp hc]
  have h : projQ p c ⬝ P ⬝ projPerp p c = lift c ⬝ Lbwd p c P := by
    simp only [Lbwd, projQ, Mat.mul_assoc]
  simp only [hsq]
  rw [h, hs_eq_tr, hs_eq_tr, adj_mul (bar_pos hp hc), ← avg_eq_adj, Mat.mul_assoc, ← Mat.mul_assoc (avg p c),
    avg_lift hp hc, one_mul]

theorem Lfwd_expand (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    hsq p (bar p c) (Lfwd p c P) = hsq p p (leakA p c P) + hsq p p (leakB p c P) +
      2 * hs p p (leakA p c P) (leakB p c P) := by
  rw [hsq_Lfwd hp hc, hsq_add]; grind

theorem Lbwd_expand (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    hsq (bar p c) p (Lbwd p c P) = hsq p p (leakA p c P) + hsq p p (leakB p c P) -
      2 * hs p p (leakA p c P) (leakB p c P) := by
  rw [hsq_Lbwd hp hc, hsq_sub]; grind

/-- **Parallelogram law.** -/
theorem parallelogram_law (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    (hsq p (bar p c) (Lfwd p c P) + hsq (bar p c) p (Lbwd p c P)) / 2 =
      hsq p p (leakA p c P) + hsq p p (leakB p c P) := by
  rw [Lfwd_expand hp hc, Lbwd_expand hp hc]; grind

/-- **Asymmetry law.** -/
theorem asymmetry_law (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    (hsq p (bar p c) (Lfwd p c P) - hsq (bar p c) p (Lbwd p c P)) / 4 =
      hs p p (leakA p c P) (leakB p c P) := by
  rw [Lfwd_expand hp hc, Lbwd_expand hp hc]; grind

/-- **Product bound.** -/
theorem product_bound (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    hsq (bar p c) (bar p c) (defect p c P 2) ≤
        hsq (bar p c) p (Lbwd p c P) * hsq p (bar p c) (Lfwd p c P) ∧
      hsq (bar p c) p (Lbwd p c P) * hsq p (bar p c) (Lfwd p c P) =
        (hsq p p (leakA p c P) + hsq p p (leakB p c P)) *
          (hsq p p (leakA p c P) + hsq p p (leakB p c P)) -
        4 * (hs p p (leakA p c P) (leakB p c P) * hs p p (leakA p c P) (leakB p c P)) := by
  have hb := bar_pos hp hc
  refine ⟨?_, ?_⟩
  · rw [defect_two hp hc]; exact hsq_mul_le hb hp hb _ _
  · rw [Lfwd_expand hp hc, Lbwd_expand hp hc]; grind

/-! ## When both parts pass to the quotient -/

theorem leaks_zero_iff_defects (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    (leakA p c P = 0 ∧ leakB p c P = 0) ↔ (Lfwd p c P = 0 ∧ Lbwd p c P = 0) := by
  have hb := bar_pos hp hc
  constructor
  · rintro ⟨hA, hB⟩
    have e1 := Lfwd_expand hp hc P
    have e2 := Lbwd_expand hp hc P
    have z : hs p p (0 : Mat N N) 0 = 0 := hsq_zero p p
    rw [hA, hB, hsq_zero, z] at e1 e2
    exact ⟨hsq_eq_zero hp hb (by grind), hsq_eq_zero hb hp (by grind)⟩
  · rintro ⟨hF, hB⟩
    have e := parallelogram_law hp hc P
    rw [hF, hB, hsq_zero, hsq_zero] at e
    have h1 := hsq_nonneg hp hp (leakA p c P)
    have h2 := hsq_nonneg hp hp (leakB p c P)
    exact ⟨hsq_eq_zero hp hp (by grind), hsq_eq_zero hp hp (by grind)⟩

/-- **Preservation criterion.** `P` commutes with the projection exactly when neither the
reversible nor the curl part leaks. -/
theorem commute_iff_leaks_zero (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    P ⬝ projQ p c - projQ p c ⬝ P = 0 ↔ (leakA p c P = 0 ∧ leakB p c P = 0) := by
  have hQ := projQ_idem hp hc
  constructor
  · intro h
    have h := eq_of_sub_eq_zero h
    rw [leaks_zero_iff_defects hp hc]
    constructor
    · have e : Lfwd p c P = projPerp p c ⬝ (P ⬝ projQ p c) ⬝ lift c := by
        simp only [Lfwd, Mat.mul_assoc, projQ_lift hp hc]
      rw [e, h, projPerp, sub_mul, one_mul, ← Mat.mul_assoc, hQ, sub_self, zero_mul]
    · have e : Lbwd p c P = avg p c ⬝ (projQ p c ⬝ P) ⬝ projPerp p c := by
        rw [← Mat.mul_assoc, avg_projQ hp hc, Lbwd]
      rw [e, ← h, projPerp, mul_sub, mul_one, Mat.mul_assoc (avg p c), Mat.mul_assoc P, hQ, sub_self]
  · rintro ⟨hA, hB⟩
    have h1 := leak_split (p := p) (c := c) P
    have h2 := leak_split_bwd hp hc P
    rw [hA, hB] at h1 h2
    rw [adj_zero] at h2
    apply Mat.ext; intro i j
    have h1 := congrFun (congrFun h1 i) j
    have h2 := congrFun (congrFun h2 i) j
    simp only [projPerp, sub_mul, mul_sub, one_mul, mul_one, sub_apply, add_apply, zero_apply,
      Mat.mul_assoc] at *
    grind

/-! ## Scaling the curl part -/

/-- The chain with its curl part scaled by `g`. -/
def curlScale (p : Fin N → Rat) (P : Mat N N) (g : Rat) : Mat N N :=
  revPart p P + g • curlPart p P

theorem curlScale_one (P : Mat N N) : curlScale p P 1 = P := by
  apply Mat.ext; intro i j
  simp only [curlScale, revPart, curlPart, add_apply, sub_apply, smul_apply]; grind

theorem curlScale_zero (P : Mat N N) : curlScale p P 0 = revPart p P := by
  apply Mat.ext; intro i j
  simp only [curlScale, add_apply, smul_apply]; grind

theorem curlScale_parts (hp : Pos p) (P : Mat N N) (g : Rat) :
    revPart p (curlScale p P g) = revPart p P ∧
      curlPart p (curlScale p P g) = g • curlPart p P := by
  have h := hodge_unique (p := p) (P := curlScale p P g) rfl (revPart_selfAdjoint hp P)
    (by rw [adj_smul, curlPart_skewAdjoint hp]; apply Mat.ext; intro i j
        simp only [smul_apply, neg_apply]; grind)
  exact ⟨h.1.symm, h.2.symm⟩

theorem curlScale_leaks (hp : Pos p) (P : Mat N N) (g : Rat) :
    leakA p c (curlScale p P g) = leakA p c P ∧
      leakB p c (curlScale p P g) = g • leakB p c P := by
  simp only [leakA, leakB, leak, curlScale_parts hp, mul_smul, smul_mul, and_self]

/-- **Trace under curl scaling**, for every chain and every partition. -/
theorem trace_curlScale (hp : Pos p) (hc : Onto c) (P : Mat N N) (g : Rat) :
    tr (defect p c (curlScale p P g) 2) =
      hsq p p (leakA p c P) - g * g * hsq p p (leakB p c P) := by
  rw [trace_law hp hc, (curlScale_leaks hp P g).1, (curlScale_leaks hp P g).2, hsq_smul]

theorem lift_avg_inj (hp : Pos p) (hc : Onto c) {X Y : Mat M M}
    (h : lift c ⬝ X ⬝ avg p c = lift c ⬝ Y ⬝ avg p c) : X = Y := by
  have key : ∀ Z : Mat M M, avg p c ⬝ (lift c ⬝ Z ⬝ avg p c) ⬝ lift c = Z := fun Z => by
    rw [Mat.mul_assoc, Mat.mul_assoc, avg_lift hp hc, mul_one, ← Mat.mul_assoc, avg_lift hp hc,
      one_mul]
  rw [← key X, h, key]

/-- **Curl cancellation**, forward case `B = -A` and backward case `B = A`. -/
theorem curl_cancellation (hp : Pos p) (hc : Onto c) (P : Mat N N) (g : Rat)
    (h : leakB p c P = -leakA p c P ∨ leakB p c P = leakA p c P) :
    defect p c (curlScale p P g) 2 = (1 - g * g) • defect p c (revPart p P) 2 := by
  have hB0 : leakB p c (revPart p P) = 0 ∧ leakA p c (revPart p P) = leakA p c P := by
    have h0 := curlScale_leaks (c := c) hp P 0
    rw [curlScale_zero] at h0
    refine ⟨?_, h0.1⟩
    rw [h0.2]; apply Mat.ext; intro i j; simp only [smul_apply, zero_apply]; grind
  apply lift_avg_inj hp hc
  rw [mul_smul, smul_mul, hodge_block hp hc, hodge_block hp hc, (curlScale_leaks hp P g).1,
    (curlScale_leaks hp P g).2, hB0.1, hB0.2, adj_zero, zero_mul, mul_zero, zero_mul]
  have hn : ∀ X : Mat N N, -X = (-1 : Rat) • X := fun X => Mat.ext fun i j => by
    rw [neg_apply, smul_apply]; grind
  rcases h with h | h <;> rw [h] <;>
    simp only [hn, adj_smul, mul_smul, smul_mul] <;> apply Mat.ext <;> intro i j <;>
    simp only [add_apply, sub_apply, smul_apply, zero_apply] <;> grind

/-- Forward lumpability is exactly `B = -A`. -/
theorem Lfwd_zero_iff (hp : Pos p) (hc : Onto c) (P : Mat N N) :
    Lfwd p c P = 0 ↔ leakB p c P = -leakA p c P := by
  have e := hsq_Lfwd hp hc P
  constructor
  · intro h
    rw [h, hsq_zero] at e
    have h2 := hsq_eq_zero hp hp e.symm
    apply Mat.ext; intro i j
    have := congrFun (congrFun h2 i) j
    simp only [add_apply, zero_apply, neg_apply] at *; grind
  · intro h
    have h2 : leakA p c P + leakB p c P = 0 := by
      rw [h]; apply Mat.ext; intro i j; simp only [add_apply, neg_apply, zero_apply]; grind
    rw [h2, hsq_zero] at e
    exact hsq_eq_zero hp (bar_pos hp hc) e

end Algebra
end DeepCoarseGraining
