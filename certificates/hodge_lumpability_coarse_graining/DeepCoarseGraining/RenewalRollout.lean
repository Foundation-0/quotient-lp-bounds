import DeepCoarseGraining.HodgeLumpability

/-!
# Exact renewal expansion of the `t`-step defect, and its norm bound
-/

namespace DeepCoarseGraining
open Mat

variable {N M : Nat}

/-- Sum of the matrices `f 0, ..., f (k - 1)`. -/
def msum {n m : Nat} : Nat → (Nat → Mat n m) → Mat n m
  | 0, _ => 0
  | k + 1, f => f 0 + msum k (fun i => f (i + 1))

/-- Sum of the numbers `f 0, ..., f (k - 1)`. -/
def rsum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | k + 1, f => f 0 + rsum k (fun i => f (i + 1))

theorem msum_congr {n m : Nat} {k : Nat} {f g : Nat → Mat n m} (h : ∀ i, i < k → f i = g i) :
    msum k f = msum k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [msum]
    rw [h 0 (by omega), ih (fun i hi => h (i + 1) (by omega))]

theorem mul_msum {n m l : Nat} (X : Mat n m) (k : Nat) (f : Nat → Mat m l) :
    X ⬝ msum k f = msum k (fun i => X ⬝ f i) := by
  induction k generalizing f with
  | zero => exact mul_zero X
  | succ k ih => simp only [msum, mul_add, ih]

/-- One term: first departure at step `j`, then `r` steps outside, then return. -/
def renewalTerm (p : Fin N → Rat) (c : Fin N → Fin M) (P : Mat N N) (j r s : Nat) : Mat M M :=
  pow (quot p c P) j ⬝ (Lbwd p c P ⬝ (pow (projPerp p c ⬝ P ⬝ projPerp p c) r ⬝
    (Lfwd p c P ⬝ (avg p c ⬝ pow P s ⬝ lift c))))

section
variable {p : Fin N → Rat} {c : Fin N → Fin M}

/-- Splitting the escaped part at its last departure. -/
theorem escape_expansion (hp : Pos p) (hc : Onto c) (P : Mat N N) (s : Nat) :
    projPerp p c ⬝ pow P s ⬝ lift c = msum s (fun r =>
      pow (projPerp p c ⬝ P ⬝ projPerp p c) r ⬝
        (Lfwd p c P ⬝ (avg p c ⬝ pow P (s - 1 - r) ⬝ lift c))) := by
  induction s with
  | zero => simp only [pow, mul_one, projPerp_lift hp hc, msum]
  | succ s ih =>
    have e : projPerp p c ⬝ pow P (s + 1) ⬝ lift c =
        Lfwd p c P ⬝ (avg p c ⬝ pow P s ⬝ lift c) +
        (projPerp p c ⬝ P ⬝ projPerp p c) ⬝ (projPerp p c ⬝ pow P s ⬝ lift c) := by
      have h1 : (projPerp p c ⬝ P ⬝ projPerp p c) ⬝ (projPerp p c ⬝ pow P s ⬝ lift c) =
          projPerp p c ⬝ P ⬝ projPerp p c ⬝ pow P s ⬝ lift c := by
        rw [← Mat.mul_assoc, ← Mat.mul_assoc, Mat.mul_assoc (projPerp p c ⬝ P) (projPerp p c),
          projPerp_idem hp hc]
      have h2 : Lfwd p c P ⬝ (avg p c ⬝ pow P s ⬝ lift c) =
          projPerp p c ⬝ P ⬝ projQ p c ⬝ pow P s ⬝ lift c := by
        simp only [Lfwd, projQ, Mat.mul_assoc]
      have h3 : projPerp p c = one N - projQ p c := rfl
      rw [h1, h2, ← add_mul, ← add_mul, ← mul_add]
      have h4 : projQ p c + projPerp p c = one N := by
        rw [h3]; apply Mat.ext; intro i j; simp only [add_apply, sub_apply]; grind
      rw [h4, mul_one]; simp only [pow, Mat.mul_assoc]
    rw [e, ih, mul_msum, msum]
    congr 1
    · simp only [pow, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    · refine msum_congr fun r _ => ?_
      rw [show s + 1 - 1 - (r + 1) = s - 1 - r by omega]
      simp only [pow, Mat.mul_assoc]

theorem defect_step (hp : Pos p) (hc : Onto c) (P : Mat N N) (t : Nat) :
    defect p c P (t + 1) =
      Lbwd p c P ⬝ (projPerp p c ⬝ pow P t ⬝ lift c) + quot p c P ⬝ defect p c P t := by
  have h1 : Lbwd p c P ⬝ (projPerp p c ⬝ pow P t ⬝ lift c) =
      avg p c ⬝ P ⬝ projPerp p c ⬝ pow P t ⬝ lift c := by
    rw [Lbwd, ← Mat.mul_assoc, ← Mat.mul_assoc, Mat.mul_assoc (avg p c ⬝ P), projPerp_idem hp hc]
  rw [h1]
  simp only [defect, pow, projPerp, quot, projQ, mul_sub, sub_mul, mul_one, Mat.mul_assoc]
  apply Mat.ext; intro i j; simp only [add_apply, sub_apply]; grind

theorem defect_zero (hp : Pos p) (hc : Onto c) (P : Mat N N) : defect p c P 0 = 0 := by
  simp only [defect, pow, mul_one, avg_lift hp hc, sub_self]

theorem defect_one (P : Mat N N) : defect p c P 1 = 0 := by
  simp only [defect, pow, mul_one, quot, sub_self]

/-- **Renewal identity**, for every `t >= 2` and every square matrix. The sum runs over `j + r <= t - 2`. -/
theorem renewal_identity (hp : Pos p) (hc : Onto c) (P : Mat N N) (t : Nat) (ht : 2 ≤ t) :
    avg p c ⬝ pow P t ⬝ lift c - pow (quot p c P) t =
      msum (t - 1) fun j => msum (t - 1 - j) fun r => renewalTerm p c P j r (t - 2 - j - r) := by
  have key : ∀ s, defect p c P (s + 1) =
      msum s fun j => msum (s - j) fun r => renewalTerm p c P j r (s - 1 - j - r) := by
    intro s
    induction s with
    | zero => exact defect_one P
    | succ s ih =>
      rw [defect_step hp hc, ih, escape_expansion hp hc, mul_msum, mul_msum]
      simp only [msum]
      congr 1
      · simp only [renewalTerm, pow, one_mul]
        refine Eq.trans ?_ (msum_congr (k := s + 1) (g := fun r => Lbwd p c P ⬝
          (pow (projPerp p c ⬝ P ⬝ projPerp p c) r ⬝ (Lfwd p c P ⬝
            (avg p c ⬝ pow P (s + 1 - 1 - 0 - r) ⬝ lift c)))) fun r _ => rfl)
        simp only [msum, pow, one_mul, Nat.sub_zero]
      · refine msum_congr fun j _ => ?_
        rw [mul_msum, show s + 1 - (j + 1) = s - j by omega]
        refine msum_congr fun r _ => ?_
        rw [show s + 1 - 1 - (j + 1) - r = s - 1 - j - r by omega]
        simp only [renewalTerm, pow, Mat.mul_assoc]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have := key s
  simp only [defect] at this
  rw [this]
  rw [show s + 1 - 1 = s by omega, show s + 1 - 2 = s - 1 by omega]

/-! ## Contractions -/

theorem lift_bounded : Bounded p (bar p c) 1 (lift c) := by
  intro f
  have h : ∀ i, act (lift c) f i = f (c i) := fun i => by
    refine Eq.trans (fsum_congr fun a => ?_) (fsum_single (c i) f)
    simp only [lift, aggU]
    by_cases h : c i = a
    · subst h; simp only [ite_true]; grind
    · have h' : ¬ a = c i := fun e => h e.symm
      simp only [h, h', ite_false]; grind
  have e : nsq p (act (lift c) f) = nsq (bar p c) f := by
    simp only [nsq, inner, h, bar, ← fsum_mul_right]
    rw [fsum_comm]
    refine fsum_congr fun i => Eq.symm (Eq.trans (fsum_congr fun a => ?_)
      (fsum_single (c i) (fun a => p i * f a * f a)))
    by_cases h : c i = a
    · subst h; simp only [ite_true]
    · have h' : ¬ a = c i := fun e => h e.symm
      simp only [h, h', ite_false]; grind
  rw [e]; grind

theorem act_sub (X Y : Mat N M) (f : Fin M → Rat) (i : Fin N) :
    act (X - Y) f i = act X f i - act Y f i := by
  simp only [act, sub_apply, ← fsum_sub]; exact fsum_congr fun j => by grind

theorem inner_adj (hp : Pos p) {q : Fin M → Rat} (hq : Pos q) (X : Mat N M) (f : Fin N → Rat)
    (g : Fin M → Rat) : inner p f (act X g) = inner q (act (adj p q X) f) g := by
  have _ := hp
  simp only [inner, act, ← fsum_mul_left, ← fsum_mul_right]
  rw [fsum_comm]
  exact fsum_congr fun j => fsum_congr fun i => by have := hq j; simp only [adj]; grind

/-- Self-adjoint projections are contractions. -/
theorem proj_bounded (hp : Pos p) {Q : Mat N N} (hQ : Q ⬝ Q = Q) (hs : adj p p Q = Q) :
    Bounded p p 1 Q := by
  intro f
  have h1 : inner p f (act Q f) = nsq p (act Q f) := by
    have := inner_adj hp hp Q (act Q f) f
    rw [hs, ← act_mul, hQ] at this
    rw [nsq, this]; exact fsum_congr fun i => by grind
  have h2 : 0 ≤ nsq p (fun i => f i - act Q f i) :=
    fsum_nonneg fun i => by
      have := Rat.mul_nonneg (a := p i) (by have := hp i; grind) (sq_nonneg (f i - act Q f i))
      grind
  have h3 : nsq p (fun i => f i - act Q f i) =
      nsq p f - 2 * inner p f (act Q f) + nsq p (act Q f) := by
    simp only [nsq, inner, ← fsum_mul_left]
    rw [← fsum_sub, ← fsum_add]; exact fsum_congr fun i => by grind
  grind

theorem projPerp_bounded (hp : Pos p) (hc : Onto c) : Bounded p p 1 (projPerp p c) :=
  proj_bounded hp (projPerp_idem hp hc) (projPerp_selfAdjoint hp hc)

theorem avg_bounded (hp : Pos p) (hc : Onto c) : Bounded (bar p c) p 1 (avg p c) := by
  intro f
  have h1 : nsq (bar p c) (act (avg p c) f) = nsq p (act (projQ p c) f) := by
    have e := inner_adj hp (bar_pos hp hc) (lift c) (act (lift c) (act (avg p c) f)) (act (avg p c) f)
    rw [← avg_eq_adj, ← act_mul (avg p c), avg_lift hp hc] at e
    have h : ∀ g, act (one M) g = g := fun g => by
      funext i
      refine Eq.trans (fsum_congr fun r => ?_) (fsum_single i g)
      by_cases h : r = i
      · subst h; simp only [one, ite_true]; grind
      · have h' : ¬ i = r := fun e => h e.symm
        simp only [one, h, h', ite_false]; grind
    rw [h] at e
    rw [projQ, act_mul]; exact e.symm
  rw [h1]
  exact proj_bounded hp (projQ_idem hp hc) (projQ_selfAdjoint hp hc) f

/-! ## Norm bound -/

theorem two_mul_le {x y z : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z * z ≤ x * x * (y * y)) :
    z ≤ x * y := by
  have hxy := Rat.mul_nonneg hx hy
  by_cases hz : z ≤ x * y
  · exact hz
  · have hz : x * y < z := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left (a := x * y) (b := z) (c := x * y) (by grind) hxy
    have h2 := Rat.mul_lt_mul_of_pos_left hz (show 0 < z by grind)
    grind

/-- Triangle inequality in squared form, relative to a common scale `C`. -/
theorem triangle_sq {n m : Nat} {p : Fin n → Rat} {q : Fin m → Rat} (hp : Pos p) (hq : Pos q)
    {X Y : Mat n m} {a b C : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hX : hsq p q X ≤ a * a * C) (hY : hsq p q Y ≤ b * b * C) :
    hsq p q (X + Y) ≤ (a + b) * (a + b) * C := by
  have h1 := hs_cs hp hq X Y
  have h2 : hsq p q X * hsq p q Y ≤ (a * a * C) * (b * b * C) := by
    have e1 := Rat.mul_le_mul_of_nonneg_left hY (hsq_nonneg hp hq X)
    have e2 := Rat.mul_le_mul_of_nonneg_right hX
      (Rat.mul_nonneg (sq_nonneg b) hC)
    grind
  have h3 : hs p q X Y ≤ (a * b) * C :=
    two_mul_le (Rat.mul_nonneg ha hb) hC (by grind)
  rw [hsq_add]; grind

theorem rsum_nonneg {k : Nat} {f : Nat → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ rsum k f := by
  induction k generalizing f with
  | zero => simp only [rsum]; grind
  | succ k ih => have := h 0; have := ih (fun i => h (i + 1)); simp only [rsum]; grind

theorem msum_sq {n m : Nat} {p : Fin n → Rat} {q : Fin m → Rat} (hp : Pos p) (hq : Pos q)
    {C : Rat} (hC : 0 ≤ C) {k : Nat} {f : Nat → Mat n m} {a : Nat → Rat} (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, hsq p q (f i) ≤ a i * a i * C) :
    hsq p q (msum k f) ≤ rsum k a * rsum k a * C := by
  induction k generalizing f a with
  | zero => simp only [msum, rsum, hsq_zero]; grind
  | succ k ih =>
    exact triangle_sq hp hq (ha 0) (rsum_nonneg fun i => ha (i + 1)) hC (h 0)
      (ih (fun i => ha (i + 1)) (fun i => h (i + 1)))

/-- Total weight of the renewal sum when the outside block contracts by `rho`. -/
def renewalWeight (rho : Rat) (t : Nat) : Rat :=
  rsum (t - 1) fun j => rsum (t - 1 - j) fun r => rho ^ r

theorem outside_bounded (hp : Pos p) (hc : Onto c) {P : Mat N N} (hP : Stoch P)
    (hinv : Invariant p P) : Bounded p p 1 (projPerp p c ⬝ P ⬝ projPerp p c) := by
  have h := ((projPerp_bounded hp hc).mul (stoch_bounded hp hP hinv)).mul (projPerp_bounded hp hc)
  simpa only [Rat.mul_one] using h

theorem quot_bounded (hp : Pos p) (hc : Onto c) {P : Mat N N} (hP : Stoch P)
    (hinv : Invariant p P) : Bounded (bar p c) (bar p c) 1 (quot p c P) := by
  have h := ((avg_bounded hp hc).mul (stoch_bounded hp hP hinv)).mul (lift_bounded (p := p) (c := c))
  simpa only [quot, Rat.mul_one] using h

theorem one_pow' (k : Nat) : (1 : Rat) ^ k = 1 := by
  induction k with
  | zero => exact Rat.pow_zero _
  | succ k ih => rw [Rat.pow_succ, ih]; grind

theorem pow_nonneg' {r : Rat} (h : 0 ≤ r) (k : Nat) : 0 ≤ r ^ k := by
  induction k with
  | zero => rw [Rat.pow_zero]; decide +kernel
  | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih h

theorem term_bound (hp : Pos p) (hc : Onto c) {P : Mat N N} (hP : Stoch P) (hinv : Invariant p P)
    {rho : Rat} (hr : Bounded p p rho (projPerp p c ⬝ P ⬝ projPerp p c)) (j r s : Nat) :
    hsq (bar p c) (bar p c) (renewalTerm p c P j r s) ≤
      rho ^ r * rho ^ r * (hsq (bar p c) p (Lbwd p c P) * hsq p (bar p c) (Lfwd p c P)) := by
  have hb := bar_pos hp hc
  have h1 : Bounded (bar p c) (bar p c) 1 (pow (quot p c P) j) := by
    have := (quot_bounded hp hc hP hinv).pow j; rwa [one_pow'] at this
  have h2 := hr.pow r
  have h3 : Bounded (bar p c) (bar p c) 1
      (adj (bar p c) (bar p c) (avg p c ⬝ pow P s ⬝ lift c)) := by
    have hs : ∀ s, adj p p (pow P s) = pow (adj p p P) s := fun s => by
      induction s with
      | zero => exact adj_one hp
      | succ s ih => rw [pow, adj_mul hp, ih, ← pow_succ']
    have e : adj (bar p c) (bar p c) (avg p c ⬝ pow P s ⬝ lift c) =
        avg p c ⬝ pow (adj p p P) s ⬝ lift c := by
      rw [adj_mul hp, adj_mul hp, adj_avg hp hc, ← avg_eq_adj, hs, Mat.mul_assoc]
    rw [e]
    have hs := adj_stoch hp hP hinv
    have h := (stoch_bounded hp hs.1 hs.2).pow s
    rw [one_pow'] at h
    have h := ((avg_bounded hp hc).mul h).mul (lift_bounded (p := p) (c := c))
    simpa only [Rat.mul_one] using h
  have b1 := hsq_mul_left_le hb h1 (Lbwd p c P ⬝ (pow (projPerp p c ⬝ P ⬝ projPerp p c) r ⬝
    (Lfwd p c P ⬝ (avg p c ⬝ pow P s ⬝ lift c))))
  have b2 := hsq_mul_le hb hp hb (Lbwd p c P) (pow (projPerp p c ⬝ P ⬝ projPerp p c) r ⬝
    (Lfwd p c P ⬝ (avg p c ⬝ pow P s ⬝ lift c)))
  have b3 := hsq_mul_left_le hb h2 (Lfwd p c P ⬝ (avg p c ⬝ pow P s ⬝ lift c))
  have b4 := hsq_mul_right_le hp hb hb h3 (Lfwd p c P)
  have n1 := hsq_nonneg hb hp (Lbwd p c P)
  have b5 := Rat.mul_le_mul_of_nonneg_left b4 (sq_nonneg (rho ^ r))
  have b6 := Rat.mul_le_mul_of_nonneg_left b3 n1
  have b7 := Rat.mul_le_mul_of_nonneg_left b5 n1
  simp only [renewalTerm]
  grind

/-- **Rollout bound with mixing.** If the outside block contracts by `rho`, the `t`-step defect is
bounded with weight `sum_{j + r <= t - 2} rho^r`. -/
theorem rollout_bound_mixing (hp : Pos p) (hc : Onto c) {P : Mat N N} (hP : Stoch P)
    (hinv : Invariant p P) {rho : Rat} (h0 : 0 ≤ rho)
    (hr : Bounded p p rho (projPerp p c ⬝ P ⬝ projPerp p c)) (t : Nat) (ht : 2 ≤ t) :
    hsq (bar p c) (bar p c) (defect p c P t) ≤ renewalWeight rho t * renewalWeight rho t *
      (hsq (bar p c) p (Lbwd p c P) * hsq p (bar p c) (Lfwd p c P)) := by
  have hb := bar_pos hp hc
  have hC := Rat.mul_nonneg (hsq_nonneg hb hp (Lbwd p c P)) (hsq_nonneg hp hb (Lfwd p c P))
  rw [defect, renewal_identity hp hc P t ht]
  exact msum_sq hb hb hC (fun j => rsum_nonneg fun r => pow_nonneg' h0 r) fun j =>
    msum_sq hb hb hC (fun r => pow_nonneg' h0 r) fun r => term_bound hp hc hP hinv hr j r _

theorem rsum_const (k : Nat) : rsum k (fun _ => 1) = (k : Rat) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rsum, ih, Rat.natCast_add]; grind

theorem renewalWeight_one (t : Nat) : renewalWeight 1 (t + 1) = ((t + 1 : Nat) : Rat) * t / 2 := by
  have key : ∀ s : Nat, rsum s (fun j => ((s - j : Nat) : Rat)) = ((s + 1 : Nat) : Rat) * s / 2 := by
    intro s
    induction s with
    | zero => decide +kernel
    | succ s ih =>
      simp only [rsum]
      have : (fun i => ((s + 1 - (i + 1) : Nat) : Rat)) = fun i => ((s - i : Nat) : Rat) :=
        funext fun i => by rw [show s + 1 - (i + 1) = s - i by omega]
      rw [this, ih]; simp only [Nat.sub_zero, Rat.natCast_add]; grind
  simp only [renewalWeight, one_pow', rsum_const, Nat.add_sub_cancel, key]

/-- **Rollout bound.** No hypothesis is needed besides invariance of `p`. -/
theorem rollout_bound (hp : Pos p) (hc : Onto c) {P : Mat N N} (hP : Stoch P)
    (hinv : Invariant p P) (t : Nat) (ht : 2 ≤ t) :
    hsq (bar p c) (bar p c) (defect p c P t) ≤
      ((t : Rat) * (t - 1) / 2) * ((t : Rat) * (t - 1) / 2) *
      (hsq (bar p c) p (Lbwd p c P) * hsq p (bar p c) (Lfwd p c P)) := by
  have h := rollout_bound_mixing hp hc hP hinv (rho := 1) (by decide +kernel)
    (outside_bounded hp hc hP hinv) t ht
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [renewalWeight_one] at h
  have e : (((s + 1 : Nat) : Rat) * (((s + 1 : Nat) : Rat) - 1) / 2) = ((s + 1 : Nat) : Rat) * s / 2 := by
    simp only [Rat.natCast_add]; grind
  rw [e]; exact h

/-- Forward or backward lumpability alone makes every multi-step defect vanish. -/
theorem defect_zero_of_lumpable (hp : Pos p) (hc : Onto c) (P : Mat N N)
    (h : Lfwd p c P = 0 ∨ Lbwd p c P = 0) (t : Nat) (ht : 2 ≤ t) : defect p c P t = 0 := by
  rw [defect, renewal_identity hp hc P t ht]
  have z : ∀ {k : Nat} {f : Nat → Mat M M}, (∀ i, f i = 0) → msum k f = 0 := by
    intro k f h
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      simp only [msum, h 0, ih fun i => h (i + 1)]
      apply Mat.ext; intro i j; simp only [add_apply, zero_apply]; grind
  refine z fun j => z fun r => ?_
  rcases h with h | h <;> simp only [renewalTerm, h, zero_mul, mul_zero]

end
end DeepCoarseGraining
