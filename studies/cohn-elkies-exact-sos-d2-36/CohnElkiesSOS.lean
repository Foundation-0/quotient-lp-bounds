import Init

/-!
Exact polynomial part of the radial Cohn–Elkies certificate.

Status: uncompiled_source, Lean 4.37.1.
The Laguerre transform below is algebraic. Identifying it with the Euclidean
Fourier transform on Gaussians and applying Poisson summation are external
analytic steps. The final examples are independent cubic test certificates.
-/

namespace CohnElkiesSOS

/-! ## Dense polynomials over the core rational numbers

Coefficients start at degree zero. Trailing zeros are allowed. Literal list
equality suffices for checking an identity, even without canonical trimming.
-/

abbrev Poly := List Rat

def addPoly : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addPoly p q

def scale (c : Rat) : Poly → Poly
  | [] => []
  | a :: p => (c * a) :: scale c p

def subPoly (p q : Poly) : Poly := addPoly p (scale (-1) q)

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => addPoly (scale a q) (0 :: mulPoly p q)

/-! ## Laguerre expansion and diagonal Fourier action

For m = d/2 the parameter is m - 1. The pair holds consecutive polynomials
Lₙ, Lₙ₊₁. The recurrence uses
(n+2)Lₙ₊₂ = (2n+2+m-s)Lₙ₊₁ - (n+m)Lₙ.
-/

def lagPair (m : Rat) : Nat → Poly × Poly
  | 0 => ([1], [m, -1])
  | n + 1 =>
    let (p, q) := lagPair m n
    let r : Rat := n
    let u := mulPoly [2 * r + 2 + m, -1] q
    (q, scale (1 / (r + 2)) (subPoly u (scale (r + m) p)))

def laguerre (d k : Nat) : Poly := (lagPair ((d : Rat) / 2) k).1

/-- Sparse expansion as (index, coefficient) pairs. -/
abbrev Modes := List (Nat × Rat)

def expand (d : Nat) : Modes → Poly
  | [] => []
  | (k, a) :: cs => addPoly (scale a (laguerre d k)) (expand d cs)

def fourier : Modes → Modes
  | [] => []
  | (k, a) :: cs => (k, (-1 : Rat) ^ k * a) :: fourier cs

theorem mode_eigenvalue (k : Nat) (a : Rat) :
    fourier [(k, a)] = [(k, (-1 : Rat) ^ k * a)] := rfl

theorem sign_square (k : Nat) : (-1 : Rat) ^ k * (-1 : Rat) ^ k = 1 := by
  induction k with
  | zero => rw [Rat.pow_zero, Rat.one_mul]
  | succ k ih =>
    rw [Rat.pow_succ, Rat.mul_neg, Rat.mul_one, Rat.neg_mul, Rat.mul_neg,
        Rat.neg_neg, ih]

theorem fourier_involution (cs : Modes) : fourier (fourier cs) = cs := by
  induction cs with
  | nil => rfl
  | cons entry cs ih =>
    rcases entry with ⟨k, a⟩
    simp only [fourier, ← Rat.mul_assoc, sign_square, Rat.one_mul, ih]

theorem expand_involution (d : Nat) (cs : Modes) :
    expand d (fourier (fourier cs)) = expand d cs := by
  rw [fourier_involution]

/-! ## Semantics

State the required laws explicitly so the sign theorems can apply in an
ordered extension of the rationals as well. No real-number library is needed.
-/

structure Target (R : Type) [OfNat R 0] [OfNat R 1] [Add R] [Mul R] [Neg R] [LE R] where
  embed : Rat → R
  mapZero : embed 0 = 0
  mapOne : embed 1 = 1
  mapAdd : ∀ a b, embed (a + b) = embed a + embed b
  mapMul : ∀ a b, embed (a * b) = embed a * embed b
  mapNeg : ∀ a, embed (-a) = -embed a
  zeroAdd : ∀ a : R, 0 + a = a
  addZero : ∀ a : R, a + 0 = a
  addComm : ∀ a b : R, a + b = b + a
  addAssoc : ∀ a b c : R, a + b + c = a + (b + c)
  addLeftComm : ∀ a b c : R, a + (b + c) = b + (a + c)
  mulZero : ∀ a : R, a * 0 = 0
  zeroMul : ∀ a : R, 0 * a = 0
  mulOne : ∀ a : R, a * 1 = a
  mulAssoc : ∀ a b c : R, a * b * c = a * (b * c)
  mulLeftComm : ∀ a b c : R, a * (b * c) = b * (a * c)
  addMul : ∀ a b c : R, (a + b) * c = a * c + b * c
  mulAdd : ∀ a b c : R, a * (b + c) = a * b + a * c
  negOneMul : ∀ a : R, (-1) * a = -a
  zeroLeZero : (0 : R) ≤ 0
  mapNonneg : ∀ a : Rat, 0 ≤ a → 0 ≤ embed a
  addNonneg : ∀ a b : R, 0 ≤ a → 0 ≤ b → 0 ≤ a + b
  mulNonneg : ∀ a b : R, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  squareNonneg : ∀ a : R, 0 ≤ a * a
  shiftNonneg : ∀ a b : R, b ≤ a → 0 ≤ a + -b
  negNonneg : ∀ a : R, 0 ≤ -a → a ≤ 0

def rationals : Target Rat where
  embed := fun a => a
  mapZero := rfl
  mapOne := rfl
  mapAdd := fun _ _ => rfl
  mapMul := fun _ _ => rfl
  mapNeg := fun _ => rfl
  zeroAdd := Rat.zero_add
  addZero := Rat.add_zero
  addComm := Rat.add_comm
  addAssoc := Rat.add_assoc
  addLeftComm := Rat.add_left_comm
  mulZero := Rat.mul_zero
  zeroMul := Rat.zero_mul
  mulOne := Rat.mul_one
  mulAssoc := Rat.mul_assoc
  mulLeftComm := fun a b c => by
    rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
  addMul := Rat.add_mul
  mulAdd := Rat.mul_add
  negOneMul := fun a => by rw [Rat.neg_mul, Rat.one_mul]
  zeroLeZero := Rat.le_refl
  mapNonneg := fun _ h => h
  addNonneg := fun _ _ => Rat.add_nonneg
  mulNonneg := fun _ _ => Rat.mul_nonneg
  squareNonneg := fun a => by
    cases Rat.nonneg_total a with
    | inl h => exact Rat.mul_nonneg h h
    | inr h =>
      have hh := Rat.mul_nonneg h h
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hh
      exact hh
  shiftNonneg := fun a b h => by
    rw [← Rat.sub_eq_add_neg]
    exact (Rat.le_iff_sub_nonneg b a).mp h
  negNonneg := fun a h => by
    have ha := Rat.le_neg_iff.mp h
    rw [Rat.neg_zero] at ha
    exact ha

section Evaluation

variable {R : Type} [OfNat R 0] [OfNat R 1] [Add R] [Mul R] [Neg R] [LE R]

def eval (M : Target R) (x : R) : Poly → R
  | [] => 0
  | a :: p => M.embed a + x * eval M x p

variable (M : Target R) (x : R)

theorem eval_add (p q : Poly) :
    eval M x (addPoly p q) = eval M x p + eval M x q := by
  induction p generalizing q with
  | nil => rw [addPoly, eval, M.zeroAdd]
  | cons a p ih =>
    cases q with
    | nil => simp only [addPoly, eval, M.addZero]
    | cons b q =>
      simp only [addPoly, eval, ih, M.mapAdd, M.mulAdd]
      rw [M.addAssoc, M.addAssoc, M.addLeftComm (M.embed b)]

theorem eval_scale (a : Rat) (p : Poly) :
    eval M x (scale a p) = M.embed a * eval M x p := by
  induction p with
  | nil => rw [scale, eval, M.mulZero]
  | cons b p ih =>
    simp only [scale, eval, M.mapMul, ih]
    rw [M.mulAdd, M.mulLeftComm x]

theorem eval_sub (p q : Poly) :
    eval M x (subPoly p q) = eval M x p + -(eval M x q) := by
  rw [subPoly, eval_add, eval_scale, M.mapNeg, M.mapOne, M.negOneMul]

theorem eval_mul (p q : Poly) :
    eval M x (mulPoly p q) = eval M x p * eval M x q := by
  induction p with
  | nil => rw [mulPoly, eval, M.zeroMul]
  | cons a p ih =>
    rw [mulPoly, eval_add, eval_scale]
    simp only [eval, M.mapZero, M.zeroAdd, ih, M.addMul, M.mulAssoc]

theorem eval_shift (t : Rat) :
    eval M x [-t, 1] = x + -(M.embed t) := by
  simp only [eval, M.mapNeg, M.mapOne, M.mulZero, M.addZero, M.mulOne]
  exact M.addComm _ _

theorem eval_laguerre_mode (d k : Nat) :
    eval M x (expand d (fourier [(k, 1)])) =
      M.embed ((-1 : Rat) ^ k) * eval M x (laguerre d k) := by
  simp only [mode_eigenvalue, Rat.mul_one, expand, eval_add, eval_scale,
             eval, M.addZero]

end Evaluation

/-! ## Weighted squares and shifted half-lines -/

abbrev Rows := List (Rat × Poly)

def weightsOK : Rows → Bool
  | [] => true
  | (w, _) :: rs => decide (0 ≤ w) && weightsOK rs

def sos : Rows → Poly
  | [] => []
  | (w, p) :: rs => addPoly (scale w (mulPoly p p)) (sos rs)

def halfLine (t : Rat) (a b : Rows) : Poly :=
  addPoly (sos a) (mulPoly [-t, 1] (sos b))

section Soundness

variable {R : Type} [OfNat R 0] [OfNat R 1] [Add R] [Mul R] [Neg R] [LE R]
variable (M : Target R) (x : R)

theorem sos_nonneg (rs : Rows) (h : weightsOK rs = true) :
    0 ≤ eval M x (sos rs) := by
  induction rs with
  | nil => exact M.zeroLeZero
  | cons row rs ih =>
    rcases row with ⟨w, p⟩
    rw [weightsOK, Bool.and_eq_true_iff] at h
    rw [sos, eval_add, eval_scale, eval_mul]
    exact M.addNonneg _ _
      (M.mulNonneg _ _ (M.mapNonneg w (of_decide_eq_true h.1)) (M.squareNonneg _))
      (ih h.2)

theorem halfLine_nonneg (t : Rat) (a b : Rows)
    (ha : weightsOK a = true) (hb : weightsOK b = true)
    (hx : M.embed t ≤ x) : 0 ≤ eval M x (halfLine t a b) := by
  rw [halfLine, eval_add, eval_mul, eval_shift]
  exact M.addNonneg _ _ (sos_nonneg M x a ha)
    (M.mulNonneg _ _ (M.shiftNonneg _ _ hx) (sos_nonneg M x b hb))

theorem Q_nonneg (Q : Poly) (a b : Rows)
    (ha : weightsOK a = true) (hb : weightsOK b = true)
    (ident : Q = halfLine 0 a b) (hx : 0 ≤ x) : 0 ≤ eval M x Q := by
  rw [ident]
  apply halfLine_nonneg M x 0 a b ha hb
  rw [M.mapZero]
  exact hx

theorem P_nonpos (P : Poly) (t : Rat) (g h : Rows)
    (hg : weightsOK g = true) (hh : weightsOK h = true)
    (ident : scale (-1) P = halfLine t g h) (hx : M.embed t ≤ x) :
    eval M x P ≤ 0 := by
  have hn := halfLine_nonneg M x t g h hg hh hx
  rw [← ident, eval_scale, M.mapNeg, M.mapOne, M.negOneMul] at hn
  exact M.negNonneg _ hn

end Soundness

/-! ## Executable input conditions and their consequences -/

structure Witness where
  t : Rat
  modes : Modes
  a : Rows
  b : Rows
  g : Rows
  h : Rows

def P (d : Nat) (w : Witness) := expand d w.modes
def Q (d : Nat) (w : Witness) := expand d (fourier w.modes)

def Valid (d : Nat) (w : Witness) : Prop :=
  0 < w.t ∧
  0 < eval rationals 0 (P d w) ∧
  eval rationals 0 (P d w) = eval rationals 0 (Q d w) ∧
  weightsOK w.a = true ∧ weightsOK w.b = true ∧
  weightsOK w.g = true ∧ weightsOK w.h = true ∧
  Q d w = halfLine 0 w.a w.b ∧
  scale (-1) (P d w) = halfLine w.t w.g w.h

theorem Valid.signs {d : Nat} {w : Witness} (ok : Valid d w)
    {R : Type} [OfNat R 0] [OfNat R 1] [Add R] [Mul R] [Neg R] [LE R]
    (M : Target R) (x : R) :
    (0 ≤ x → 0 ≤ eval M x (Q d w)) ∧
    (M.embed w.t ≤ x → eval M x (P d w) ≤ 0) := by
  rcases ok with ⟨_, _, _, ha, hb, hg, hh, eqQ, eqP⟩
  exact ⟨Q_nonneg M x _ _ _ ha hb eqQ, P_nonpos M x _ _ _ _ hg hh eqP⟩

/-! ## Cubic certificates

The diagonal action, Laguerre expansion, positive normalization, two exact
coefficient identities and all weights are included in each kernel goal.
-/

def d2 : Witness where
  t := 47 / 6
  modes := [(0, 52), (1, -6), (2, -2), (3, 6)]
  a := [(2, [-5, 1])]
  b := [(1, [-6, 1])]
  g := [(2, [1]), (95 / 6, [-8, 1])]
  h := [(72, [1]), (1, [-8, 1])]

def d4 : Witness where
  t := 59 / 6
  modes := [(0, 110), (1, -12), (2, -4), (3, 6)]
  a := [(2, [-7, 1])]
  b := [(1, [-8, 1])]
  g := [(10 / 3, [1]), (119 / 6, [-10, 1])]
  h := [(112, [1]), (1, [-10, 1])]

def d8 : Witness where
  t := 83 / 6
  modes := [(0, 322), (1, -30), (2, -8), (3, 6)]
  a := [(2, [-11, 1])]
  b := [(1, [-12, 1])]
  g := [(2, [1]), (167 / 6, [-14, 1])]
  h := [(216, [1]), (1, [-14, 1])]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem check_d2 : Valid 2 d2 := by
  unfold Valid
  decide +kernel

theorem check_d4 : Valid 4 d4 := by
  unfold Valid
  decide +kernel

theorem check_d8 : Valid 8 d8 := by
  unfold Valid
  decide +kernel

end CohnElkiesSOS
