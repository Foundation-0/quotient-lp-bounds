import DeepCoarseGraining.Basic

/-!
# Weighted inner products, adjoints and the reversible/curl split

`p` and `q` are positive weights on the rows and columns of a matrix. The adjoint and the
Hilbert-Schmidt product are taken in the weighted spaces `L^2(p)` and `L^2(q)`. Weights need not
add to one.
-/

namespace DeepCoarseGraining
open Mat

variable {n m k l : Nat}

/-- All weights are positive. -/
def Pos (p : Fin n → Rat) : Prop := ∀ i, 0 < p i

/-- Weighted adjoint: `(X^*) j i = p i * X i j / q j`. -/
def adj (p : Fin n → Rat) (q : Fin m → Rat) (X : Mat n m) : Mat m n :=
  fun j i => p i * X i j / q j

/-- Weighted Hilbert-Schmidt product. -/
def hs (p : Fin n → Rat) (q : Fin m → Rat) (X Y : Mat n m) : Rat :=
  fsum n fun i => fsum m fun j => p i * X i j * Y i j / q j

/-- Squared Hilbert-Schmidt norm. -/
def hsq (p : Fin n → Rat) (q : Fin m → Rat) (X : Mat n m) : Rat := hs p q X X

/-- Weighted inner product of vectors. -/
def inner (p : Fin n → Rat) (f g : Fin n → Rat) : Rat := fsum n fun i => p i * f i * g i

/-- Squared weighted norm of a vector. -/
def nsq (p : Fin n → Rat) (f : Fin n → Rat) : Rat := inner p f f

/-- A matrix acting on a vector. -/
def act (X : Mat n m) (f : Fin m → Rat) : Fin n → Rat := fun i => fsum m fun j => X i j * f j

/-- Nonnegative entries, each row adding to one. -/
structure Stoch (P : Mat n m) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row : ∀ i, fsum m (P i) = 1

/-- `p` is invariant under `P`. -/
def Invariant (p : Fin n → Rat) (P : Mat n n) : Prop :=
  ∀ j, fsum n (fun i => p i * P i j) = p j

/-- Self-adjoint chains. By `reversible_iff` this is detailed balance. -/
def Reversible (p : Fin n → Rat) (P : Mat n n) : Prop := adj p p P = P

/-! ## Algebra of the adjoint -/

theorem adj_mul {p : Fin n → Rat} {q : Fin k → Rat} {r : Fin m → Rat} (hq : Pos q)
    (X : Mat n k) (Y : Mat k m) : adj p r (X ⬝ Y) = adj q r Y ⬝ adj p q X := by
  apply Mat.ext; intro j i
  have e : adj p r (X ⬝ Y) j i = (p i / r j) * fsum k (fun s => X i s * Y s j) := by
    simp only [adj, mul]; grind
  rw [e, ← fsum_mul_left]
  exact fsum_congr fun s => by have := hq s; simp only [adj]; grind

theorem adj_adj {p : Fin n → Rat} {q : Fin m → Rat} (hp : Pos p) (hq : Pos q) (X : Mat n m) :
    adj q p (adj p q X) = X := by
  apply Mat.ext; intro i j
  have := hp i; have := hq j
  simp only [adj]; grind

theorem adj_add (p : Fin n → Rat) (q : Fin m → Rat) (X Y : Mat n m) :
    adj p q (X + Y) = adj p q X + adj p q Y := by
  apply Mat.ext; intro i j; simp only [adj, add_apply]; grind

theorem adj_sub (p : Fin n → Rat) (q : Fin m → Rat) (X Y : Mat n m) :
    adj p q (X - Y) = adj p q X - adj p q Y := by
  apply Mat.ext; intro i j; simp only [adj, sub_apply]; grind

theorem adj_smul (p : Fin n → Rat) (q : Fin m → Rat) (c : Rat) (X : Mat n m) :
    adj p q (c • X) = c • adj p q X := by
  apply Mat.ext; intro i j; simp only [adj, smul_apply]; grind

theorem adj_zero (p : Fin n → Rat) (q : Fin m → Rat) : adj p q (0 : Mat n m) = 0 := by
  apply Mat.ext; intro i j; simp only [adj, zero_apply]; grind

theorem adj_one {p : Fin n → Rat} (hp : Pos p) : adj p p (one n) = one n := by
  apply Mat.ext; intro i j
  have := hp i
  by_cases h : i = j
  · subst h; simp only [adj, one, ite_true]; grind
  · have h' : ¬ j = i := fun e => h e.symm
    simp only [adj, one, h, h', ite_false]; grind

theorem reversible_iff {p : Fin n → Rat} (hp : Pos p) (P : Mat n n) :
    Reversible p P ↔ ∀ i j, p i * P i j = p j * P j i := by
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    have := hp i
    simp only [adj] at *; grind
  · intro h
    apply Mat.ext; intro i j
    have := h i j; have := hp i
    simp only [adj]; grind

/-! ## The Hilbert-Schmidt product -/

theorem hs_eq_tr (p : Fin n → Rat) (q : Fin m → Rat) (X Y : Mat n m) :
    hs p q X Y = tr (adj p q X ⬝ Y) := by
  simp only [hs, tr, mul]
  rw [fsum_comm]
  exact fsum_congr fun j => fsum_congr fun i => by simp only [adj]; grind

theorem hs_symm (p : Fin n → Rat) (q : Fin m → Rat) (X Y : Mat n m) :
    hs p q X Y = hs p q Y X :=
  fsum_congr fun i => fsum_congr fun j => by grind

theorem hs_add_right (p : Fin n → Rat) (q : Fin m → Rat) (X Y Z : Mat n m) :
    hs p q X (Y + Z) = hs p q X Y + hs p q X Z := by
  rw [hs_eq_tr, hs_eq_tr, hs_eq_tr, mul_add, tr_add]

theorem hs_sub_right (p : Fin n → Rat) (q : Fin m → Rat) (X Y Z : Mat n m) :
    hs p q X (Y - Z) = hs p q X Y - hs p q X Z := by
  rw [hs_eq_tr, hs_eq_tr, hs_eq_tr, mul_sub, tr_sub]

theorem hs_smul_right (p : Fin n → Rat) (q : Fin m → Rat) (c : Rat) (X Y : Mat n m) :
    hs p q X (c • Y) = c * hs p q X Y := by
  rw [hs_eq_tr, hs_eq_tr, mul_smul, tr_smul]

theorem hsq_add (p : Fin n → Rat) (q : Fin m → Rat) (X Y : Mat n m) :
    hsq p q (X + Y) = hsq p q X + 2 * hs p q X Y + hsq p q Y := by
  simp only [hsq]
  rw [hs_add_right, hs_symm p q (X + Y) X, hs_symm p q (X + Y) Y, hs_add_right, hs_add_right,
    hs_symm p q Y X]
  grind

theorem hsq_smul (p : Fin n → Rat) (q : Fin m → Rat) (c : Rat) (X : Mat n m) :
    hsq p q (c • X) = c * c * hsq p q X := by
  simp only [hsq]
  rw [hs_smul_right, hs_symm, hs_smul_right]; grind

theorem hsq_sub (p : Fin n → Rat) (q : Fin m → Rat) (X Y : Mat n m) :
    hsq p q (X - Y) = hsq p q X - 2 * hs p q X Y + hsq p q Y := by
  simp only [hsq]
  rw [hs_sub_right, hs_symm p q (X - Y) X, hs_symm p q (X - Y) Y, hs_sub_right, hs_sub_right,
    hs_symm p q Y X]
  grind

theorem sq_div_nonneg {a x b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * x * x / b := by
  have h1 : 0 ≤ x * x := by
    rcases Rat.le_total (a := 0) (b := x) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind
  have h2 : 0 ≤ b⁻¹ := inv_nonneg hb
  have := Rat.mul_nonneg (Rat.mul_nonneg ha h1) h2
  rw [Rat.div_def]; grind

theorem hsq_nonneg {p : Fin n → Rat} {q : Fin m → Rat} (hp : Pos p) (hq : Pos q) (X : Mat n m) :
    0 ≤ hsq p q X :=
  fsum_nonneg fun i => fsum_nonneg fun j => sq_div_nonneg (by have := hp i; grind)
    (by have := hq j; grind)

theorem hsq_zero (p : Fin n → Rat) (q : Fin m → Rat) : hsq p q (0 : Mat n m) = 0 := by
  simp only [hsq]
  rw [hs_eq_tr, mul_zero]; exact fsum_zero _

/-- A matrix of norm zero is zero. -/
theorem hsq_eq_zero {p : Fin n → Rat} {q : Fin m → Rat} (hp : Pos p) (hq : Pos q) {X : Mat n m}
    (h : hsq p q X = 0) : X = 0 := by
  apply Mat.ext; intro i j
  have hn : ∀ i j, 0 ≤ p i * X i j * X i j / q j := fun i j =>
    sq_div_nonneg (by have := hp i; grind) (by have := hq j; grind)
  have h1 := fsum_eq_zero (fun i => fsum_nonneg (hn i)) h i
  have h2 := fsum_eq_zero (hn i) h1 j
  have hpi := hp i; have hqj := hq j
  have h3 : X i j * X i j = 0 := by grind
  rcases Rat.mul_eq_zero.mp h3 with h | h <;> exact h

theorem hs_adj {p : Fin n → Rat} {q : Fin m → Rat} (hp : Pos p) (hq : Pos q) (X Y : Mat n m) :
    hs q p (adj p q X) (adj p q Y) = hs p q X Y := by
  simp only [hs]
  rw [fsum_comm]
  exact fsum_congr fun i => fsum_congr fun j => by
    have := hp i; have := hq j; simp only [adj]; grind

theorem hsq_adj {p : Fin n → Rat} {q : Fin m → Rat} (hp : Pos p) (hq : Pos q) (X : Mat n m) :
    hsq q p (adj p q X) = hsq p q X := hs_adj hp hq X X

/-! ## The reversible and curl parts -/

/-- Reversible part `(P + P^*) / 2`. -/
def revPart (p : Fin n → Rat) (P : Mat n n) : Mat n n := (1 / 2 : Rat) • (P + adj p p P)

/-- Curl part `(P - P^*) / 2`. -/
def curlPart (p : Fin n → Rat) (P : Mat n n) : Mat n n := (1 / 2 : Rat) • (P - adj p p P)

/-- The split `P = P_rev + P_curl`. -/
theorem hodge_split (p : Fin n → Rat) (P : Mat n n) : P = revPart p P + curlPart p P := by
  apply Mat.ext; intro i j
  simp only [revPart, curlPart, add_apply, sub_apply, smul_apply]; grind

theorem hodge_split_adj (p : Fin n → Rat) (P : Mat n n) :
    adj p p P = revPart p P - curlPart p P := by
  apply Mat.ext; intro i j
  simp only [revPart, curlPart, add_apply, sub_apply, smul_apply]; grind

theorem revPart_selfAdjoint {p : Fin n → Rat} (hp : Pos p) (P : Mat n n) :
    adj p p (revPart p P) = revPart p P := by
  rw [revPart, adj_smul, adj_add, adj_adj hp hp]
  apply Mat.ext; intro i j; simp only [add_apply, smul_apply]; grind

theorem curlPart_skewAdjoint {p : Fin n → Rat} (hp : Pos p) (P : Mat n n) :
    adj p p (curlPart p P) = -curlPart p P := by
  rw [curlPart, adj_smul, adj_sub, adj_adj hp hp]
  apply Mat.ext; intro i j; simp only [sub_apply, neg_apply, smul_apply]; grind

/-- The split into a self-adjoint and a skew-adjoint part is unique. -/
theorem hodge_unique {p : Fin n → Rat} {P H K : Mat n n} (hs : P = H + K)
    (hH : adj p p H = H) (hK : adj p p K = -K) : H = revPart p P ∧ K = curlPart p P := by
  subst hs
  constructor <;> apply Mat.ext <;> intro i j <;>
    simp only [revPart, curlPart, adj_add, hH, hK, add_apply, sub_apply, neg_apply, smul_apply] <;>
    grind

/-- Self-adjoint and skew-adjoint matrices are orthogonal. -/
theorem hs_orthogonal {p : Fin n → Rat} (hp : Pos p) {H K : Mat n n}
    (hH : adj p p H = H) (hK : adj p p K = -K) : hs p p H K = 0 := by
  have h := hs_adj hp hp H K
  rw [hH, hK] at h
  have h2 : hs p p H (-K) = - hs p p H K := by
    have : -K = (-1 : Rat) • K := Mat.ext fun i j => by rw [neg_apply, smul_apply]; grind
    rw [this, hs_smul_right]; grind
  grind

theorem hodge_orthogonal {p : Fin n → Rat} (hp : Pos p) (P : Mat n n) :
    hs p p (revPart p P) (curlPart p P) = 0 :=
  hs_orthogonal hp (revPart_selfAdjoint hp P) (curlPart_skewAdjoint hp P)

/-- Pythagoras for the split. -/
theorem hodge_pythagoras {p : Fin n → Rat} (hp : Pos p) (P : Mat n n) :
    hsq p p P = hsq p p (revPart p P) + hsq p p (curlPart p P) := by
  have h := hsq_add p p (revPart p P) (curlPart p P)
  rw [← hodge_split, hodge_orthogonal hp] at h; grind

/-! ## Cauchy-Schwarz -/

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind

/-- A quadratic that is never negative has nonpositive discriminant. -/
theorem quad_cs {u s v : Rat} (h : ∀ t : Rat, 0 ≤ v + 2 * t * s + t * t * u) (hu : 0 ≤ u) :
    s * s ≤ u * v := by
  by_cases hu0 : u = 0
  · by_cases hs : s = 0
    · subst hs; subst hu0; grind
    · have h1 := h (-(v + 1) / (2 * s))
      have h2 : 2 * (-(v + 1) / (2 * s)) * s = -(v + 1) := by grind
      rw [h2, hu0] at h1; grind
  · have h1 := h (-s / u)
    have h2 : v + 2 * (-s / u) * s + (-s / u) * (-s / u) * u = v - s * s / u := by grind
    rw [h2] at h1
    have h3 := Rat.mul_nonneg hu h1
    have h4 : u * (v - s * s / u) = u * v - s * s := by grind
    grind

/-- Weighted Cauchy-Schwarz. A weight may vanish where `a` vanishes. -/
theorem weighted_cs {w a b : Fin n → Rat} (hw : ∀ i, 0 ≤ w i) (h0 : ∀ i, w i = 0 → a i = 0) :
    fsum n (fun i => a i * b i) * fsum n (fun i => a i * b i) ≤
      fsum n (fun i => a i * a i / w i) * fsum n (fun i => w i * b i * b i) := by
  apply quad_cs
  · intro t
    have e : fsum n (fun i => w i * b i * b i) + 2 * t * fsum n (fun i => a i * b i) +
        t * t * fsum n (fun i => a i * a i / w i) =
        fsum n (fun i => w i * (b i + t * a i / w i) * (b i + t * a i / w i)) := by
      rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_add, ← fsum_add]
      refine fsum_congr fun i => ?_
      by_cases h : w i = 0
      · have := h0 i h; rw [this, h]; grind
      · grind
    rw [e]
    exact fsum_nonneg fun i => by
      have := Rat.mul_nonneg (hw i) (sq_nonneg (b i + t * a i / w i)); grind
  · exact fsum_nonneg fun i => by
      have h1 := Rat.mul_nonneg (sq_nonneg (a i)) (inv_nonneg (hw i))
      rw [Rat.div_def]; exact h1

theorem hs_cs {p : Fin n → Rat} {q : Fin m → Rat} (hp : Pos p) (hq : Pos q) (X Y : Mat n m) :
    hs p q X Y * hs p q X Y ≤ hsq p q X * hsq p q Y := by
  apply quad_cs _ (hsq_nonneg hp hq X)
  intro t
  have h := hsq_nonneg hp hq (Y + t • X)
  rw [hsq_add, hsq_smul, hs_smul_right, hs_symm] at h
  grind

/-- The Hilbert-Schmidt norm is submultiplicative. -/
theorem hsq_mul_le {p : Fin n → Rat} {q : Fin k → Rat} {r : Fin m → Rat} (hp : Pos p) (hq : Pos q)
    (hr : Pos r) (X : Mat n k) (Y : Mat k m) :
    hsq p r (X ⬝ Y) ≤ hsq p q X * hsq q r Y := by
  have e : hsq p q X * hsq q r Y = fsum n fun i => fsum m fun j =>
      p i / r j * (fsum k (fun s => X i s * X i s / q s) * fsum k (fun s => q s * Y s j * Y s j)) := by
    have e1 : hsq p q X = fsum n fun i => p i * fsum k (fun s => X i s * X i s / q s) :=
      fsum_congr fun i => by rw [← fsum_mul_left]; exact fsum_congr fun s => by grind
    have e2 : hsq q r Y = fsum m fun j => fsum k (fun s => q s * Y s j * Y s j) / r j := by
      simp only [hsq, hs]
      rw [fsum_comm]
      exact fsum_congr fun j => by
        rw [Rat.div_def, ← fsum_mul_right]; exact fsum_congr fun s => by grind
    rw [e1, e2, ← fsum_mul_right]
    exact fsum_congr fun i => by rw [← fsum_mul_left]; exact fsum_congr fun j => by grind
  rw [e]
  refine fsum_le fun i => fsum_le fun j => ?_
  have h := weighted_cs (w := q) (a := X i) (b := fun s => Y s j) (fun s => by have := hq s; grind)
    (fun s hs => by have := hq s; grind)
  have hc : 0 ≤ p i / r j := by
    have h1 := hp i; have h2 := inv_nonneg (a := r j) (by have := hr j; grind)
    rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) h2
  have h3 := Rat.mul_le_mul_of_nonneg_left h hc
  simp only [mul]; grind

/-! ## Contractions -/

/-- `K` multiplies weighted norms by at most `c`, stated with squares. -/
def Bounded (p : Fin n → Rat) (q : Fin m → Rat) (c : Rat) (K : Mat n m) : Prop :=
  ∀ f, nsq p (act K f) ≤ c * c * nsq q f

/-- **Jensen contraction.** A chain does not increase the norm weighted by an invariant weight. -/
theorem jensen_contraction {p : Fin n → Rat} {P : Mat n n} (hp : Pos p) (hP : Stoch P)
    (hinv : Invariant p P) (f : Fin n → Rat) : nsq p (act P f) ≤ nsq p f := by
  have h1 : ∀ i, act P f i * act P f i ≤ fsum n (fun j => P i j * f j * f j) := by
    intro i
    have h := weighted_cs (w := P i) (a := P i) (b := f) (hP.nonneg i) (fun _ h => h)
    have e : fsum n (fun j => P i j * P i j / P i j) = 1 := by
      rw [← hP.row i]; exact fsum_congr fun j => by grind
    rw [e] at h; simp only [act]; grind
  have h2 : nsq p f = fsum n fun i => p i * fsum n (fun j => P i j * f j * f j) := by
    have : nsq p f = fsum n fun j => fsum n fun i => p i * (P i j * f j * f j) :=
      fsum_congr fun j => by
        have e := hinv j
        rw [show p j * f j * f j = p j * (f j * f j) by grind, ← e, ← fsum_mul_right]
        exact fsum_congr fun i => by grind
    rw [this, fsum_comm]
    exact fsum_congr fun i => by rw [← fsum_mul_left]
  rw [h2]
  exact fsum_le fun i => by
    have := Rat.mul_le_mul_of_nonneg_left (h1 i) (c := p i) (by have := hp i; grind); grind

theorem stoch_bounded {p : Fin n → Rat} {P : Mat n n} (hp : Pos p) (hP : Stoch P)
    (hinv : Invariant p P) : Bounded p p 1 P := fun f => by
  have := jensen_contraction hp hP hinv f; grind

theorem act_mul (X : Mat n k) (Y : Mat k m) (f : Fin m → Rat) : act (X ⬝ Y) f = act X (act Y f) := by
  funext i
  simp only [act, mul, ← fsum_mul_right, ← fsum_mul_left]
  rw [fsum_comm]
  exact fsum_congr fun r => fsum_congr fun s => by grind

theorem Bounded.mul {p : Fin n → Rat} {q : Fin k → Rat} {r : Fin m → Rat} {c d : Rat}
    {X : Mat n k} {Y : Mat k m} (hX : Bounded p q c X) (hY : Bounded q r d Y) :
    Bounded p r (c * d) (X ⬝ Y) := fun f => by
  rw [act_mul]
  have h1 := hX (act Y f)
  have h2 := Rat.mul_le_mul_of_nonneg_left (hY f) (sq_nonneg c)
  grind

theorem Bounded.one (p : Fin n → Rat) : Bounded p p 1 (Mat.one n) := fun f => by
  have : act (Mat.one n) f = f := by
    funext i
    refine Eq.trans (fsum_congr fun r => ?_) (fsum_single i f)
    by_cases h : r = i
    · subst h; simp only [Mat.one, ite_true]; grind
    · have h' : ¬ i = r := fun e => h e.symm
      simp only [Mat.one, h, h', ite_false]; grind
  rw [this]; grind

theorem Bounded.pow {p : Fin n → Rat} {c : Rat} {X : Mat n n} (hX : Bounded p p c X) (t : Nat) :
    Bounded p p (c ^ t) (Mat.pow X t) := by
  induction t with
  | zero => rw [Rat.pow_zero]; exact Bounded.one p
  | succ t ih => rw [Rat.pow_succ, Rat.mul_comm]; exact hX.mul ih

/-- A bounded factor on the left. -/
theorem hsq_mul_left_le {p : Fin n → Rat} {q : Fin k → Rat} {r : Fin m → Rat} (hr : Pos r) {c : Rat}
    {K : Mat n k} (hK : Bounded p q c K) (Z : Mat k m) :
    hsq p r (K ⬝ Z) ≤ c * c * hsq q r Z := by
  have e : ∀ {a : Nat} (w : Fin a → Rat) (X : Mat a m),
      hsq w r X = fsum m fun j => (r j)⁻¹ * nsq w (fun i => X i j) := by
    intro a w X
    simp only [hsq, hs]
    rw [fsum_comm]
    exact fsum_congr fun j => by
      simp only [nsq, inner]; rw [← fsum_mul_left]; exact fsum_congr fun i => by grind
  rw [e, e, ← fsum_mul_left]
  refine fsum_le fun j => ?_
  have h := Rat.mul_le_mul_of_nonneg_left (hK fun s => Z s j)
    (inv_nonneg (a := r j) (by have := hr j; grind))
  have e2 : act K (fun s => Z s j) = fun i => (K ⬝ Z) i j := rfl
  rw [e2] at h; grind

/-- A factor on the right whose adjoint is bounded. -/
theorem hsq_mul_right_le {p : Fin n → Rat} {q : Fin k → Rat} {r : Fin m → Rat} (hp : Pos p)
    (hq : Pos q) (hr : Pos r) {c : Rat} {K : Mat k m} (hK : Bounded r q c (adj q r K)) (Z : Mat n k) :
    hsq p r (Z ⬝ K) ≤ c * c * hsq p q Z := by
  rw [← hsq_adj hp hr, adj_mul hq, ← hsq_adj hp hq Z]
  exact hsq_mul_left_le hp hK _

/-- The adjoint of a chain is again a chain with the same invariant weight. -/
theorem adj_stoch {p : Fin n → Rat} {P : Mat n n} (hp : Pos p) (hP : Stoch P)
    (hinv : Invariant p P) : Stoch (adj p p P) ∧ Invariant p (adj p p P) := by
  refine ⟨⟨fun i j => ?_, fun i => ?_⟩, fun j => ?_⟩
  · have h1 := Rat.mul_nonneg (a := p j) (by have := hp j; grind) (hP.nonneg j i)
    have h2 := inv_nonneg (a := p i) (by have := hp i; grind)
    simp only [adj]; rw [Rat.div_def]; exact Rat.mul_nonneg h1 h2
  · have : fsum n (adj p p P i) = fsum n (fun j => p j * P j i) * (p i)⁻¹ := by
      rw [← fsum_mul_right]; exact fsum_congr fun j => by simp only [adj]; grind
    rw [this, hinv i]; have := hp i; grind
  · have : fsum n (fun i => p i * adj p p P i j) = p j * fsum n (P j) := by
      rw [← fsum_mul_left]; exact fsum_congr fun i => by have := hp i; simp only [adj]; grind
    rw [this, hP.row j]; grind

end DeepCoarseGraining
