import GrandBraid.Tropicalization

/-!
# The exact threshold for the sign of a lifted cycle

For balanced integer lists of length `k` with integer discrepancy `d > 0`, the ordinary ratio
exceeds one for all of them exactly when `q ^ d + 1 ≥ 2 ^ (k - 1)`. The factor `2 ^ k` in the
sandwich cannot be improved when the discrepancy is unrestricted.
-/

namespace GrandBraid

/-! ## Correction products -/

/-- The product of `1 + r ^ n` over a list of natural numbers. -/
def corr (r : Rat) (l : List Nat) : Rat := prod (l.map fun n => 1 + r ^ n)

/-- Sum of a list of natural numbers. -/
def nsum : List Nat → Nat
  | [] => 0
  | n :: l => n + nsum l

@[simp] theorem corr_nil (r : Rat) : corr r [] = 1 := rfl
@[simp] theorem corr_cons (r : Rat) (n : Nat) (l : List Nat) :
    corr r (n :: l) = (1 + r ^ n) * corr r l := rfl

theorem pow_le_one' {r : Rat} (h0 : 0 < r) (h1 : r ≤ 1) (n : Nat) : r ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt h0); grind

theorem pow_lt_one' {r : Rat} (h0 : 0 < r) (h1 : r < 1) {n : Nat} (hn : 0 < n) : r ^ n < 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_right (pow_le_one' h0 (Rat.le_of_lt h1) n) (Rat.le_of_lt h0)
    grind

theorem pow_add' (r : Rat) (a b : Nat) : r ^ (a + b) = r ^ a * r ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ]; grind

theorem one_le_corr {r : Rat} (h0 : 0 < r) (l : List Nat) : 1 ≤ corr r l := by
  induction l with
  | nil => simp
  | cons n l ih =>
    have p : 0 < r ^ n := Rat.pow_pos h0
    have := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + r ^ n by grind)
    simp only [corr_cons]; grind

/-- Merging exponents: `2 Π (1 + r ^ nᵢ) ≤ 2 ^ k (1 + r ^ Σ nᵢ)`. -/
theorem merge_h {r : Rat} (h0 : 0 < r) (h1 : r ≤ 1) (l : List Nat) :
    2 * corr r l ≤ 2 ^ l.length * (1 + r ^ nsum l) := by
  induction l with
  | nil => simp [nsum]; grind
  | cons n l ih =>
    have p := pow_le_one' h0 h1 n
    have s := pow_le_one' h0 h1 (nsum l)
    have p0 : 0 < r ^ n := Rat.pow_pos h0
    have s0 : 0 < r ^ nsum l := Rat.pow_pos h0
    have t0 : (0 : Rat) < 2 ^ l.length := Rat.pow_pos (by decide)
    simp only [corr_cons, List.length_cons, nsum, pow_add', Rat.pow_succ]
    generalize r ^ n = a at *
    generalize r ^ nsum l = b at *
    generalize (2 : Rat) ^ l.length = T at *
    have a1 := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + a by grind)
    have a2 := Rat.mul_nonneg (show 0 ≤ T by grind)
      (Rat.mul_nonneg (show 0 ≤ 1 - a by grind) (show 0 ≤ 1 - b by grind))
    grind

/-- Keeping only the empty and the full subset: `Π (1 + r ^ nᵢ) ≥ 1 + r ^ Σ nᵢ`. -/
theorem corr_ge {r : Rat} (h0 : 0 < r) (l : List Nat) (hl : l ≠ []) :
    1 + r ^ nsum l ≤ corr r l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons n l ih =>
    have p0 : 0 < r ^ n := Rat.pow_pos h0
    cases l with
    | nil => simp [nsum]
    | cons m l =>
      have := Rat.mul_le_mul_of_nonneg_left (ih (by simp)) (show 0 ≤ 1 + r ^ n by grind)
      have s0 : 0 < r ^ nsum (m :: l) := Rat.pow_pos h0
      rw [corr_cons, show nsum (n :: m :: l) = n + nsum (m :: l) from rfl, pow_add']
      grind

/-- The square of the product is at least `4 ^ k r ^ Σ nᵢ`, strictly when the sum is positive. -/
theorem corr_sq {r : Rat} (h0 : 0 < r) (h1 : r < 1) (l : List Nat) :
    4 ^ l.length * r ^ nsum l ≤ corr r l * corr r l ∧
      (0 < nsum l → 4 ^ l.length * r ^ nsum l < corr r l * corr r l) := by
  induction l with
  | nil => simp [nsum]
  | cons n l ih =>
    have p0 : 0 < r ^ n := Rat.pow_pos h0
    have s0 : 0 < r ^ nsum l := Rat.pow_pos h0
    have t0 : (0 : Rat) < 4 ^ l.length := Rat.pow_pos (by decide)
    have c0 := one_le_corr h0 l
    have hc : 0 < corr r l * corr r l := Rat.mul_pos (by grind) (by grind)
    have hsq : 0 ≤ (1 - r ^ n) * (1 - r ^ n) := by
      by_cases k : 1 - r ^ n = 0
      · rw [k]; grind
      · exact Rat.le_of_lt (mul_self_pos k)
    have a := Rat.mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 4 * r ^ n by grind)
    have b := Rat.mul_nonneg hsq (Rat.le_of_lt hc)
    simp only [corr_cons, List.length_cons, nsum, pow_add', Rat.pow_succ]
    refine ⟨by grind, fun hpos => ?_⟩
    rcases Nat.eq_zero_or_pos n with k | k
    · have := Rat.mul_lt_mul_of_pos_left (ih.2 (by omega)) (show 0 < 4 * r ^ n by grind)
      grind
    · have q := pow_lt_one' h0 h1 k
      have := Rat.mul_pos (mul_self_pos (show 1 - r ^ n ≠ 0 by grind)) hc
      grind

/-- Lowering the exponents by a total of `P` costs at most a factor `r ^ P` on `corr - 1`. -/
theorem reduce_group {r : Rat} (h0 : 0 < r) (h1 : r ≤ 1) (l : List Nat) (P d : Nat)
    (h : nsum l = P + d) :
    ∃ l', l'.length = l.length ∧ nsum l' = d ∧ r ^ P * (corr r l' - 1) ≤ corr r l - 1 := by
  induction l generalizing P d with
  | nil =>
    simp only [nsum] at h
    exact ⟨[], rfl, by simp only [nsum]; omega, by simp; grind⟩
  | cons n l ih =>
    simp only [nsum] at h
    have step : ∀ p n' P' d', n = n' + p → P = p + P' → d = n' + d' → nsum l = P' + d' →
        ∃ l', l'.length = (n :: l).length ∧ nsum l' = d ∧
          r ^ P * (corr r l' - 1) ≤ corr r (n :: l) - 1 := by
      intro p n' P' d' e1 e2 e3 e4
      obtain ⟨l', a1, a2, a3⟩ := ih P' d' e4
      refine ⟨n' :: l', by simp [a1], by simp only [nsum]; omega, ?_⟩
      have c1 := one_le_corr h0 l'
      have q1 := pow_le_one' h0 h1 p
      have q2 : 0 < r ^ p := Rat.pow_pos h0
      have q3 : 0 < r ^ n' := Rat.pow_pos h0
      have q4 : 0 < r ^ P' := Rat.pow_pos h0
      have q5 := pow_le_one' h0 h1 P'
      simp only [corr_cons, e1, e2, pow_add']
      generalize r ^ p = p' at *
      generalize r ^ n' = m at *
      generalize r ^ P' = Q at *
      generalize corr r l' = U at *
      generalize corr r l = V at *
      have mp := Rat.mul_pos q3 q2
      have b1 := Rat.mul_le_mul_of_nonneg_left a3 (show 0 ≤ 1 + m * p' by grind)
      have b2 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1 - p' by grind) (Rat.le_of_lt q4))
        (show 0 ≤ U - 1 by grind)
      have b3 := Rat.mul_nonneg (Rat.le_of_lt mp) (show 0 ≤ 1 - Q by grind)
      grind
    by_cases k : n ≤ P
    · exact step n 0 (P - n) d (by omega) (by omega) (by omega) (by omega)
    · exact step P (n - P) 0 (d - (n - P)) (by omega) (by omega) (by omega) (by omega)

/-- **Four corners.** `A` and `B` interpolate between corners whose values are all at least `T`,
the last one strictly. -/
theorem corner_interpolation (A B U V T : Rat) (hA : 0 < A) (hA' : A ≤ 1) (hB : 0 < B)
    (hB' : B ≤ 1) (h1 : T ≤ 2) (hU : T ≤ U) (hV : T ≤ V) (hUV : 2 * T < U * V) :
    T * ((1 + A) * (1 + B)) < 2 * ((1 + A * (U - 1)) * (1 + B * (V - 1))) := by
  have a1 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1 - A by grind) (show 0 ≤ 1 - B by grind))
    (show 0 ≤ 2 - T by grind)
  have a2 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1 - A by grind) (Rat.le_of_lt hB))
    (show 0 ≤ V - T by grind)
  have a3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hA) (show 0 ≤ 1 - B by grind))
    (show 0 ≤ U - T by grind)
  have a4 := Rat.mul_pos (Rat.mul_pos hA hB) (show 0 < U * V - 2 * T by grind)
  grind

theorem lt_of_sq_lt {a b : Rat} (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  refine Rat.not_le.mp fun k => ?_
  have h1 := Rat.mul_le_mul_of_nonneg_right k hb
  have h2 := Rat.mul_le_mul_of_nonneg_left k (show 0 ≤ a by grind)
  grind

/-- The correction inequality behind the threshold. -/
theorem corr_sharp {r : Rat} (h0 : 0 < r) (h1 : r < 1) (xp xn yp yn : List Nat) (P N d : Nat)
    (hd : 0 < d) (hxp : nsum xp = P + d) (hxn : nsum xn = N + d) (hyp : nsum yp = P)
    (hyn : nsum yn = N) (hlen : xp.length + xn.length = yp.length + yn.length)
    (hT : r ^ d * 2 ^ (xp.length + xn.length) ≤ 2 * (1 + r ^ d)) :
    r ^ d * (corr r yp * corr r yn) < corr r xp * corr r xn := by
  have h1' := Rat.le_of_lt h1
  have m1 := merge_h h0 h1' yp
  have m2 := merge_h h0 h1' yn
  obtain ⟨u, u1, u2, u3⟩ := reduce_group h0 h1' xp P d hxp
  obtain ⟨v, v1, v2, v3⟩ := reduce_group h0 h1' xn N d hxn
  have ne : ∀ l : List Nat, nsum l = d → l ≠ [] := fun l h e => by subst e; simp [nsum] at h; omega
  have gu := corr_ge h0 u (ne u u2)
  have gv := corr_ge h0 v (ne v v2)
  have su := (corr_sq h0 h1 u).2 (by omega)
  have sv := (corr_sq h0 h1 v).2 (by omega)
  have c1 := one_le_corr h0 yp
  have c2 := one_le_corr h0 yn
  rw [u2, u1] at su; rw [v2, v1] at sv; rw [u2] at gu; rw [v2] at gv
  rw [hyp] at m1; rw [hyn] at m2
  have pA : 0 < r ^ P := Rat.pow_pos h0
  have pB : 0 < r ^ N := Rat.pow_pos h0
  have pD : 0 < r ^ d := Rat.pow_pos h0
  have lA := pow_le_one' h0 h1' P
  have lB := pow_le_one' h0 h1' N
  have lD := pow_le_one' h0 h1' d
  have cu := one_le_corr h0 u
  have cv := one_le_corr h0 v
  have p2 : ∀ n : Nat, (0 : Rat) < 2 ^ n := fun n => Rat.pow_pos (by decide)
  have four : ∀ n : Nat, (4 : Rat) ^ n = 2 ^ n * 2 ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, ih]; grind
  -- the half threshold `T = r ^ d 2 ^ (k - 1)`
  have hk := pow_add' 2 xp.length xn.length
  have hk' := pow_add' 2 yp.length yn.length
  rw [hlen] at hk
  have pa := p2 xp.length; have pb := p2 xn.length
  have pc := p2 yp.length; have pe := p2 yn.length
  rw [four] at su sv
  rw [hlen, hk'] at hT
  rw [hk'] at hk
  generalize corr r u = U at *
  generalize corr r v = V at *
  generalize r ^ P = A at *
  generalize r ^ N = B at *
  generalize r ^ d = D at *
  generalize (2 : Rat) ^ xp.length = a at *
  generalize (2 : Rat) ^ xn.length = b at *
  generalize (2 : Rat) ^ yp.length = c at *
  generalize (2 : Rat) ^ yn.length = e at *
  have hUV : D * (a * b) < U * V := by
    refine lt_of_sq_lt (Rat.mul_nonneg (by grind) (by grind)) ?_
    have pu : 0 < a * a * D := Rat.mul_pos (Rat.mul_pos pa pa) pD
    have q1 := Rat.mul_lt_mul_of_pos_left sv pu
    have q2 := Rat.mul_lt_mul_of_pos_right su
      (show 0 < V * V from Rat.mul_pos (by grind) (by grind))
    grind
  have key := corner_interpolation A B U V (D * (c * e) / 2) pA lA pB lB (by grind) (by grind)
    (by grind) (by grind)
  have s1 : 4 * (corr r yp * corr r yn) ≤ c * e * ((1 + A) * (1 + B)) := by
    have q1 := Rat.mul_le_mul_of_nonneg_left m2 (show 0 ≤ 2 * corr r yp by grind)
    have q2 := Rat.mul_le_mul_of_nonneg_right m1
      (Rat.mul_nonneg (Rat.le_of_lt pe) (show 0 ≤ 1 + B by grind))
    grind
  have s2 : (1 + A * (U - 1)) * (1 + B * (V - 1)) ≤ corr r xp * corr r xn := by
    have q0 := Rat.mul_nonneg (Rat.le_of_lt pA) (show 0 ≤ U - 1 by grind)
    have q0' := Rat.mul_nonneg (Rat.le_of_lt pB) (show 0 ≤ V - 1 by grind)
    have q1 := Rat.mul_le_mul_of_nonneg_left (show 1 + B * (V - 1) ≤ corr r xn by grind)
      (show 0 ≤ 1 + A * (U - 1) by grind)
    have q2 := Rat.mul_le_mul_of_nonneg_right (show 1 + A * (U - 1) ≤ corr r xp by grind)
      (show 0 ≤ corr r xn by grind)
    grind
  have s3 := Rat.mul_le_mul_of_nonneg_left s1 (Rat.le_of_lt pD)
  grind

/-! ## Integer lists -/

/-- The ordinary product `Π (1 + q ^ xᵢ)`. -/
def lift (q : Rat) (x : List Int) : Rat := prod (x.map fun a => 1 + q ^ a)

/-- The sum of positive parts. -/
def posSum : List Int → Nat
  | [] => 0
  | a :: l => a.toNat + posSum l

/-- Sum of a list of integers. -/
def isum : List Int → Int
  | [] => 0
  | a :: l => a + isum l

/-- Integer discrepancy at shift zero. A shift is absorbed into both lists. -/
def igap (x y : List Int) : Int := (posSum x : Int) - posSum y

/-- `igap` is the hinge difference of the rational lists. -/
theorem igap_eq_gap (x y : List Int) :
    ((igap x y : Int) : Rat) = gap (x.map (fun z : Int => (z : Rat))) (y.map fun z : Int => (z : Rat)) 0 := by
  have key : ∀ l : List Int, ((posSum l : Int) : Rat) =
      total ((l.map fun z : Int => (z : Rat)).map fun a => hinge (0 + a)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have e : ((a.toNat : Int) : Rat) = hinge (0 + (a : Rat)) := by
        rw [Rat.zero_add]
        rcases Int.le_total 0 a with h | h
        · rw [Int.toNat_of_nonneg h, hinge_of_nonneg (by simpa using Rat.intCast_le_intCast.mpr h)]
        · have : a.toNat = 0 := by omega
          rw [this, hinge_of_nonpos (by simpa using Rat.intCast_le_intCast.mpr h)]; rfl
      simp only [List.map_cons, total_cons, ← ih, ← e, posSum]
      rw [← Rat.intCast_add]; congr 1
  unfold igap gap
  rw [← key, ← key, Rat.intCast_sub]

/-- Magnitudes of the nonnegative entries. -/
def ups : List Int → List Nat
  | [] => []
  | a :: l => if 0 ≤ a then a.toNat :: ups l else ups l

/-- Magnitudes of the negative entries. -/
def downs : List Int → List Nat
  | [] => []
  | a :: l => if 0 ≤ a then downs l else (-a).toNat :: downs l

theorem split_facts (x : List Int) :
    (ups x).length + (downs x).length = x.length ∧ nsum (ups x) = posSum x ∧
      isum x = (nsum (ups x) : Int) - nsum (downs x) := by
  induction x with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    by_cases k : 0 ≤ a
    · simp only [ups, downs, k, ite_true, List.length_cons, nsum, posSum, isum]; omega
    · simp only [ups, downs, k, ite_false, List.length_cons, nsum, posSum, isum]; omega

theorem lift_factor {q : Rat} (hq : 1 < q) (x : List Int) :
    lift q x = q ^ posSum x * (corr q⁻¹ (ups x) * corr q⁻¹ (downs x)) := by
  have inv : ∀ n : Nat, q ^ n * q⁻¹ ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := Rat.mul_inv_cancel q (by grind)
      rw [Rat.pow_succ, Rat.pow_succ]; grind
  induction x with
  | nil => simp [lift, posSum, ups, downs]
  | cons a l ih =>
    have e : lift q (a :: l) = (1 + q ^ a) * lift q l := rfl
    rw [e, ih]
    by_cases k : 0 ≤ a
    · have ha : q ^ a = q ^ a.toNat := by rw [← zpow_nat, Int.toNat_of_nonneg k]
      have := inv a.toNat
      simp only [ups, downs, k, ite_true, posSum, corr_cons, pow_add', ha]
      grind
    · have ha : q ^ a = q⁻¹ ^ (-a).toNat := by
        have h1 := inv (-a).toNat
        have h2 := zpow_neg_mul hq a
        have h3 : q ^ (-a) = q ^ (-a).toNat := by
          rw [← zpow_nat, Int.toNat_of_nonneg (by omega)]
        have h4 : 0 < q ^ (-a).toNat := Rat.pow_pos (by grind)
        rw [h3] at h2
        have : (q ^ a - q⁻¹ ^ (-a).toNat) * q ^ (-a).toNat = 0 := by grind
        rcases Rat.mul_eq_zero.mp this with h | h <;> grind
      have h0 : a.toNat = 0 := by omega
      simp only [ups, downs, k, ite_false, posSum, corr_cons, h0, Nat.zero_add, ha]
      grind

theorem lift_pos {q : Rat} (hq : 1 < q) (x : List Int) : 0 < lift q x :=
  prod_pos fun a ha => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp ha
    have := zpow_pos hq z; grind

/-- **Sharp sign threshold, sufficiency.** For balanced integer lists of length `k` with integer
discrepancy `d > 0`, the bound `2 ^ (k - 1) ≤ q ^ d + 1` forces the ordinary ratio above one. -/
theorem sign_of_pow_ge {q : Rat} (hq : 1 < q) (x y : List Int) (hlen : x.length = y.length)
    (hsum : isum x = isum y) (d : Nat) (hd : 0 < d) (hgap : igap x y = d)
    (hT : 2 ^ x.length ≤ 2 * (q ^ d + 1)) : lift q y < lift q x := by
  obtain ⟨x1, x2, x3⟩ := split_facts x
  obtain ⟨y1, y2, y3⟩ := split_facts y
  have r0 : 0 < q⁻¹ := Rat.inv_pos.mpr (by grind)
  have inv := Rat.mul_inv_cancel q (by grind)
  have r1 : q⁻¹ < 1 := by
    have := Rat.mul_lt_mul_of_pos_right hq r0; grind
  have pinv : ∀ n : Nat, q ^ n * q⁻¹ ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Rat.pow_succ, Rat.pow_succ]; grind
  unfold igap at hgap
  have main := corr_sharp r0 r1 (ups x) (downs x) (ups y) (downs y) (nsum (ups y))
    (nsum (downs y)) d hd (by omega) (by omega) rfl rfl (by omega) (by
      rw [x1]
      have := Rat.mul_le_mul_of_nonneg_left hT (Rat.le_of_lt (Rat.pow_pos (n := d) r0))
      have := pinv d; grind)
  rw [lift_factor hq x, lift_factor hq y, show posSum x = posSum y + d by omega, pow_add']
  have p1 : 0 < q ^ posSum y := Rat.pow_pos (by grind)
  have p2 : 0 < q ^ d := Rat.pow_pos (by grind)
  have := Rat.mul_lt_mul_of_pos_left main (Rat.mul_pos p1 p2)
  have := pinv d
  grind

/-! ## Necessity and optimal constants -/

/-- For small `u ≥ 0` a power stays close to one. -/
theorem pow_one_add_le {u : Rat} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : Nat) :
    (1 + u) ^ n ≤ 1 + (2 ^ n - 1) * u := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have t : (1 : Rat) ≤ 2 ^ n := one_le_pow (by decide) n
    have a := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + u by grind)
    have b := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 2 ^ n - 1 by grind) h0)
      (show 0 ≤ 1 - u by grind)
    rw [Rat.pow_succ, Rat.pow_succ]
    generalize (2 : Rat) ^ n = T at *
    grind

/-- A small enough power of `q⁻¹` keeps `(1 + u) ^ n c` below any larger bound. -/
theorem exists_small {q : Rat} (hq : 1 < q) (n : Nat) (c T : Rat) (hc : 0 < c) (h : c < T) :
    ∃ L : Nat, 0 < L ∧ ∀ M, L ≤ M → (1 + q⁻¹ ^ M) ^ n * c < T := by
  obtain ⟨L, hL⟩ := exists_pow_gt hq (2 ^ n * c / (T - c))
  have r0 : 0 < q⁻¹ := Rat.inv_pos.mpr (by grind)
  have inv := Rat.mul_inv_cancel q (by grind)
  have r1 : q⁻¹ < 1 := by have := Rat.mul_lt_mul_of_pos_right hq r0; grind
  have pinv : ∀ n : Nat, q ^ n * q⁻¹ ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Rat.pow_succ, Rat.pow_succ]; grind
  refine ⟨L + 1, by omega, fun M hM => ?_⟩
  have u0 : 0 < q⁻¹ ^ M := Rat.pow_pos r0
  have b := Rat.mul_le_mul_of_nonneg_right
    (pow_one_add_le (Rat.le_of_lt u0) (pow_le_one' r0 (Rat.le_of_lt r1) M) n) (Rat.le_of_lt hc)
  have m : q⁻¹ ^ M ≤ q⁻¹ ^ L := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show L ≤ M by omega)
    rw [pow_add']
    have := Rat.mul_le_mul_of_nonneg_left (pow_le_one' r0 (Rat.le_of_lt r1) k)
      (Rat.le_of_lt (Rat.pow_pos (n := L) r0))
    grind
  have p2 : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have h1 := (Rat.div_lt_iff (show 0 < T - c by grind)).mp hL
  have h2 := Rat.mul_lt_mul_of_pos_right h1 (Rat.pow_pos (n := L) r0)
  have h3 := pinv L
  have h4 := Rat.mul_le_mul_of_nonneg_left m (Rat.le_of_lt (Rat.mul_pos p2 hc))
  have h5 := Rat.mul_pos u0 hc
  have h6 : q ^ L * (T - c) * q⁻¹ ^ L = T - c := by
    have : q ^ L * (T - c) * q⁻¹ ^ L = (q ^ L * q⁻¹ ^ L) * (T - c) := by grind
    rw [this, h3, Rat.one_mul]
  rw [h6] at h2
  generalize q⁻¹ ^ M = u at *
  generalize (2 : Rat) ^ n = W at *
  grind

theorem replicate_facts (n : Nat) (a : Int) (q : Rat) :
    lift q (List.replicate n a) = (1 + q ^ a) ^ n ∧ isum (List.replicate n a) = n * a ∧
      posSum (List.replicate n a) = n * a.toNat := by
  induction n with
  | zero => simp [lift, isum, posSum]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · have : lift q (List.replicate (n + 1) a) = (1 + q ^ a) * lift q (List.replicate n a) := rfl
      rw [this, h1, Rat.pow_succ]; grind
    · have : isum (List.replicate (n + 1) a) = a + isum (List.replicate n a) := rfl
      rw [this, h2]; simp [Int.add_mul]; omega
    · have : posSum (List.replicate (n + 1) a) = a.toNat + posSum (List.replicate n a) := rfl
      rw [this, h3, Nat.add_mul]; omega

theorem pow_pow' (q : Rat) (a b : Nat) : (q ^ a) ^ b = q ^ (b * a) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Rat.pow_succ, ih, Nat.add_mul, pow_add']; grind

theorem mul_pow' (a b : Rat) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

/-- **Sharp sign threshold, necessity.** Below the threshold some balanced lists of length `m + 1`
with discrepancy exactly `d` have an ordinary ratio below one. -/
theorem failure_family {q : Rat} (hq : 1 < q) (m d : Nat) (hm : 0 < m) (hd : 0 < d)
    (h : 2 * (q ^ d + 1) < 2 ^ (m + 1)) :
    ∃ x y : List Int, x.length = m + 1 ∧ y.length = m + 1 ∧ isum x = isum y ∧ igap x y = d ∧
      lift q x < lift q y := by
  have qd : 0 < q ^ d := Rat.pow_pos (by grind)
  rw [Rat.pow_succ] at h
  obtain ⟨L, hL, hs⟩ := exists_small hq m (q ^ d + 1) (2 ^ m) (by grind) (by grind)
  obtain ⟨M, hMd⟩ : ∃ M, M = L + d := ⟨_, rfl⟩
  have hM : d < m * M := by
    have : 1 * M ≤ m * M := Nat.mul_le_mul_right M hm
    omega
  have hs := hs M (by omega)
  obtain ⟨a1, a2, a3⟩ := replicate_facts m (M : Int) q
  obtain ⟨b1, b2, b3⟩ := replicate_facts m 0 q
  refine ⟨-(d : Int) :: List.replicate m (M : Int),
    ((m * M - d : Nat) : Int) :: List.replicate m 0, by simp, by simp, ?_, ?_, ?_⟩
  · simp only [isum, a2, b2]
    have : ((m * M - d : Nat) : Int) = (m : Int) * M - d := by
      rw [Int.ofNat_sub (by omega)]; simp
    rw [this]; simp; omega
  · simp only [igap, posSum, a3, b3]
    have : (-(d : Int)).toNat = 0 := by omega
    rw [this]; simp; omega
  · have e1 : lift q (-(d : Int) :: List.replicate m (M : Int)) =
        (1 + q ^ (-(d : Int))) * (1 + q ^ (M : Int)) ^ m := by rw [← a1]; rfl
    have e2 : lift q (((m * M - d : Nat) : Int) :: List.replicate m 0) =
        (1 + q ^ ((m * M - d : Nat) : Int)) * (1 + q ^ (0 : Int)) ^ m := by rw [← b1]; rfl
    have pinv : ∀ n : Nat, q ^ n * q⁻¹ ^ n = 1 := by
      have := Rat.mul_inv_cancel q (by grind)
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Rat.pow_succ, Rat.pow_succ]; grind
    have neg : q ^ (-(d : Int)) * q ^ d = 1 := by
      have := zpow_neg_mul hq (d : Int)
      rw [zpow_nat] at this; grind
    have fact : (1 + q ^ M) = q ^ M * (1 + q⁻¹ ^ M) := by have := pinv M; grind
    have big : q ^ (m * M) = q ^ (m * M - d) * q ^ d := by
      rw [← pow_add']; congr 1; omega
    rw [e1, e2, zpow_nat, zpow_nat, Rat.zpow_zero, fact, mul_pow', pow_pow', big]
    have pk : 0 < q ^ (m * M - d) := Rat.pow_pos (by grind)
    have p2 : (0 : Rat) < 2 ^ m := Rat.pow_pos (by decide)
    have := Rat.mul_lt_mul_of_pos_left hs pk
    have two : (1 + 1 : Rat) = 2 := by grind
    rw [two]
    generalize (1 + q⁻¹ ^ M) ^ m = W at *
    generalize q ^ (m * M - d) = K at *
    generalize q ^ (-(d : Int)) = e at *
    generalize q ^ d = D at *
    have r1 : (1 + e) * (K * D * W) = K * (W * (D + 1)) := by
      have : (1 + e) * (K * D * W) = K * D * W + (e * D) * (K * W) := by grind
      rw [this, neg]; grind
    rw [r1]; grind

/-- **Exact uniform threshold.** For `k = m + 1 ≥ 2` and `d ≥ 1`, every balanced pair of integer
lists of length `k` with discrepancy `d` has ordinary ratio above one if and only if
`2 ^ (k - 1) - 1 ≤ q ^ d`. -/
theorem sharp_threshold {q : Rat} (hq : 1 < q) (m d : Nat) (hm : 0 < m) (hd : 0 < d) :
    (∀ x y : List Int, x.length = m + 1 → y.length = m + 1 → isum x = isum y → igap x y = d →
      1 < lift q x / lift q y) ↔ 2 ^ m - 1 ≤ q ^ d := by
  have dv : ∀ x y : List Int, 1 < lift q x / lift q y ↔ lift q y < lift q x := fun x y => by
    rw [Rat.lt_div_iff (lift_pos hq y), Rat.one_mul]
  constructor
  · intro h
    refine Rat.not_lt.mp fun k => ?_
    obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := failure_family hq m d hm hd
      (by rw [Rat.pow_succ]; grind)
    have := (dv x y).mp (h x y h1 h2 h3 h4); grind
  · intro h x y h1 h2 h3 h4
    refine (dv x y).mpr (sign_of_pow_ge hq x y (by omega) h3 d hd h4 ?_)
    rw [h1, Rat.pow_succ]; grind

/-- **The factor `2 ^ k` is optimal** at every base, in both directions, when the discrepancy is
unrestricted. -/
theorem sandwich_optimal {q : Rat} (hq : 1 < q) (m : Nat) (hm : 0 < m) (C : Rat) (hC0 : 0 < C)
    (hC : C < 2 ^ (m + 1)) :
    ∃ x y : List Int, x.length = m + 1 ∧ y.length = m + 1 ∧ isum x = isum y ∧
      lift q x / lift q y < q ^ igap x y / C ∧ q ^ igap y x * C < lift q y / lift q x := by
  obtain ⟨L, hL, hs⟩ := exists_small hq (m + 1) C (2 ^ (m + 1)) hC0 hC
  have hs := hs L (by omega)
  obtain ⟨a1, a2, a3⟩ := replicate_facts m (L : Int) q
  obtain ⟨b1, b2, b3⟩ := replicate_facts (m + 1) 0 q
  let x : List Int := -((m * L : Nat) : Int) :: List.replicate m (L : Int)
  let y : List Int := List.replicate (m + 1) 0
  have g : posSum x = m * L := by
    simp only [x, posSum, a3]
    have : (-((m * L : Nat) : Int)).toNat = 0 := by omega
    rw [this]; simp
  have g' : posSum y = 0 := by simp only [y, b3]; simp
  have px := lift_pos hq x
  have py := lift_pos hq y
  have pinv : ∀ n : Nat, q ^ n * q⁻¹ ^ n = 1 := by
    have := Rat.mul_inv_cancel q (by grind)
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Rat.pow_succ, Rat.pow_succ]; grind
  have r0 : 0 < q⁻¹ := Rat.inv_pos.mpr (by grind)
  have r1 : q⁻¹ ≤ 1 := by
    have := Rat.mul_lt_mul_of_pos_right hq r0
    have := Rat.mul_inv_cancel q (by grind); grind
  have key : lift q x * C < q ^ (m * L) * lift q y := by
    have e1 : lift q x = (1 + q ^ (-((m * L : Nat) : Int))) * (1 + q ^ (L : Int)) ^ m := by
      rw [← a1]; rfl
    have neg : q ^ (-((m * L : Nat) : Int)) = q⁻¹ ^ (m * L) := by
      have h1 := zpow_neg_mul hq ((m * L : Nat) : Int)
      rw [zpow_nat] at h1
      have h2 := pinv (m * L)
      have h3 : 0 < q ^ (m * L) := Rat.pow_pos (by grind)
      have : q ^ (m * L) * (q ^ (-((m * L : Nat) : Int)) - q⁻¹ ^ (m * L)) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h | h <;> grind
    have fact : (1 + q ^ L) = q ^ L * (1 + q⁻¹ ^ L) := by have := pinv L; grind
    have small : q⁻¹ ^ (m * L) ≤ q⁻¹ ^ L := by
      have : m * L = L + (m - 1) * L := by
        cases m with
        | zero => omega
        | succ m => simp [Nat.add_mul]; omega
      rw [this, pow_add']
      have := Rat.mul_le_mul_of_nonneg_left (pow_le_one' r0 r1 ((m - 1) * L))
        (Rat.le_of_lt (Rat.pow_pos (n := L) r0))
      grind
    have ey : lift q y = 2 ^ (m + 1) := by
      simp only [y, b1, Rat.zpow_zero]; congr 1; grind
    rw [e1, neg, zpow_nat, fact, mul_pow', pow_pow', ey]
    have pk : 0 < q ^ (m * L) := Rat.pow_pos (by grind)
    have pu : 0 < (1 + q⁻¹ ^ L) ^ m := Rat.pow_pos (by
      have : 0 < q⁻¹ ^ L := Rat.pow_pos r0
      grind)
    rw [Rat.pow_succ] at hs
    have h1 := Rat.mul_le_mul_of_nonneg_left (show 1 + q⁻¹ ^ (m * L) ≤ 1 + q⁻¹ ^ L by grind)
      (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos pk pu) hC0))
    have h2 := Rat.mul_lt_mul_of_pos_left hs pk
    grind
  refine ⟨x, y, by simp [x], by simp [y], ?_, ?_, ?_⟩
  · simp only [x, y, isum, a2, b2]; simp; omega
  · have : igap x y = ((m * L : Nat) : Int) := by simp only [igap, g, g']; simp
    rw [this, zpow_nat, Rat.div_lt_iff py, Rat.div_def]
    have ci := Rat.mul_inv_cancel C (by grind)
    have := Rat.mul_lt_mul_of_pos_right key (Rat.inv_pos.mpr hC0)
    grind
  · have : igap y x = -((m * L : Nat) : Int) := by simp only [igap, g, g']; simp
    have h1 := zpow_neg_mul hq ((m * L : Nat) : Int)
    rw [zpow_nat] at h1
    have pn := zpow_pos hq (-((m * L : Nat) : Int))
    rw [this, Rat.lt_div_iff px]
    have := Rat.mul_lt_mul_of_pos_left key pn
    grind

/-! ## The smallest failure -/

/-- Lists `(3, 3, -1)` and `(5, 0, 0)` have discrepancy one. The ratio is `81/88 < 1` at base two
and `196/183 > 1` at base three. -/
theorem base_two_fails :
    igap [3, 3, -1] [5, 0, 0] = 1 ∧ isum [3, 3, -1] = isum [5, 0, 0] ∧
    lift 2 [3, 3, -1] / lift 2 [5, 0, 0] = 81 / 88 ∧
    lift 3 [3, 3, -1] / lift 3 [5, 0, 0] = 196 / 183 ∧
    (81 / 88 : Rat) < 1 ∧ (1 : Rat) < 196 / 183 := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- These lists come from gauges `(0, 2, -1)` and scores `(3, 1, 0)`. -/
theorem base_two_fails_data :
    List.ofFn (xs (m := 2) (fun i => [0, 2, -1][i]) (fun i => [3, 1, 0][i])) = [3, 3, -1] ∧
    List.ofFn (ys (m := 2) (fun i => [0, 2, -1][i]) (fun i => [3, 1, 0][i])) = [5, 0, 0] := by
  constructor <;> decide +kernel

/-- On triangles with unit discrepancy the least integer base that always works is three. -/
theorem least_base_triangle (q : Nat) (hq : 1 < q) :
    (∀ x y : List Int, x.length = 3 → y.length = 3 → isum x = isum y → igap x y = 1 →
      1 < lift (q : Rat) x / lift (q : Rat) y) ↔ 3 ≤ q := by
  have h := sharp_threshold (q := q) (by exact_mod_cast hq) 2 1 (by decide) (by decide)
  refine h.trans ?_
  rw [Rat.pow_one]
  have e : (2 : Rat) ^ 2 - 1 = ((3 : Nat) : Rat) := by decide +kernel
  rw [e]; exact Rat.natCast_le_natCast

end GrandBraid
