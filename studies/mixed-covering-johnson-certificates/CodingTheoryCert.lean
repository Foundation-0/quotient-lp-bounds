import Init

namespace CodingBZ

variable {A B : Type}

def wt [DecidableEq A] (z : A) (x : Nat → A) : List Nat → Nat
  | [] => 0
  | i :: rest => (if x i = z then 0 else 1) + wt z x rest

theorem wt_append [DecidableEq A] (z : A) (x : Nat → A) (s t : List Nat) :
    wt z x (s ++ t) = wt z x s + wt z x t := by
  induction s with
  | nil => simp [wt]
  | cons i s ih => simp only [List.cons_append, wt, ih, Nat.add_assoc]

theorem wt_perm [DecidableEq A] (z : A) (x : Nat → A) {s t : List Nat}
    (p : List.Perm s t) : wt z x s = wt z x t := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [wt, ih]
  | swap => simp only [wt]; omega
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

/-- A systematic window. The defect counts message coordinates that need
not appear among its disjoint systematic positions. -/
structure Window (A B : Type) where
  positions : List Nat
  encode : B → Nat → A
  cost : B → Nat
  defect : Nat
  threshold : Nat
  tested : List B

def positions : List (Window A B) → List Nat
  | [] => []
  | w :: rest => w.positions ++ positions rest

def credit : List (Window A B) → Nat
  | [] => 0
  | w :: rest => (w.threshold - w.defect) + credit rest

theorem credit_le [DecidableEq A] (z : A) (x : Nat → A) (ws : List (Window A B))
    (localBound : ∀ w ∈ ws, w.threshold - w.defect ≤ wt z x w.positions) :
    credit ws ≤ wt z x (positions ws) := by
  induction ws with
  | nil => exact Nat.le_refl 0
  | cons w ws ih =>
    have head := localBound w (by simp)
    have tail := ih (fun v hv => localBound v (List.mem_cons_of_mem _ hv))
    rw [credit, positions, wt_append]
    exact Nat.add_le_add head tail

/-- The residual Brouwer–Zimmermann bound. A counterexample must have
message cost at least the tested threshold in every window. The unused
coordinates may have arbitrary nonnegative weight. -/
theorem brouwer_zimmermann [DecidableEq A] (z : A) (C : (Nat → A) → Prop)
    (coords unused : List Nat) (ws : List (Window A B)) (d : Nat)
    (partition : List.Perm coords (positions ws ++ unused))
    (representation : ∀ w ∈ ws, ∀ x, C x → ∃ m, w.encode m = x ∧
      w.cost m ≤ wt z x w.positions + w.defect)
    (complete : ∀ w ∈ ws, ∀ m, w.cost m < w.threshold → m ∈ w.tested)
    (tested : ∀ w ∈ ws, ∀ m ∈ w.tested,
      0 < wt z (w.encode m) coords → d ≤ wt z (w.encode m) coords)
    (enough : d ≤ credit ws) (x : Nat → A) (codeword : C x)
    (nonzero : 0 < wt z x coords) : d ≤ wt z x coords := by
  by_cases done : d ≤ wt z x coords
  · exact done
  have localBound : ∀ w ∈ ws, w.threshold - w.defect ≤ wt z x w.positions := by
    intro w hw
    obtain ⟨m, hm, cost⟩ := representation w hw x codeword
    by_cases low : w.cost m < w.threshold
    · have verified := tested w hw m (complete w hw m low)
      rw [hm] at verified
      exact False.elim (done (verified nonzero))
    · omega
  have residual := credit_le z x ws localBound
  rw [wt_perm z x partition, wt_append]
  omega

end CodingBZ

namespace CodingPauli

/-- Labels are pairs of vectors over the base field. The extension basis
is (1, θ), with θ + conjugate θ = t and θ times conjugate θ = s.
P is the additive group of phase exponents. Only the indicated laws of
the vector addition, trace pairing and scalar operations are needed. -/
structure Data (V F P : Type) where
  shift : V → V → V
  swapShift : ∀ x y z, shift (shift x y) z = shift (shift x z) y
  dot : V → V → F
  symm : ∀ x y, dot x y = dot y x
  zero : F
  t : F
  s : F
  add : F → F → F
  mul : F → F → F
  sub : F → F → F
  subZero : ∀ x y, sub x y = zero → x = y
  tr : F → P
  plus : P → P → P
  exchange : ∀ x y z u, plus (plus x y) (plus z u) = plus (plus x z) (plus y u)
  traceAdd : ∀ b x y, tr (dot b (shift x y)) = plus (tr (dot b x)) (tr (dot b y))

variable {V F P : Type} (D : Data V F P)

def hermitian (w v : V × V) : F × F :=
  (D.add (D.dot w.1 v.1) (D.add (D.mul D.t (D.dot w.1 v.2)) (D.mul D.s (D.dot w.2 v.2))),
   D.sub (D.dot w.2 v.1) (D.dot w.1 v.2))

/-- Action on basis index and phase exponent. -/
def act (w : V × V) (state : V × P) : V × P :=
  (D.shift state.1 w.1, D.plus state.2 (D.tr (D.dot w.2 state.1)))

theorem hermitian_commute (w v : V × V)
    (orthogonal : hermitian D w v = (D.zero, D.zero)) (state : V × P) :
    act D w (act D v state) = act D v (act D w state) := by
  have coeff : D.sub (D.dot w.2 v.1) (D.dot w.1 v.2) = D.zero :=
    congrArg Prod.snd orthogonal
  have cross := Eq.trans (D.subZero _ _ coeff) (D.symm w.1 v.2)
  simp only [act, D.traceAdd]
  rw [D.swapShift state.1 v.1 w.1, cross, D.exchange state.2 (D.tr (D.dot v.2 state.1))
    (D.tr (D.dot w.2 state.1)) (D.tr (D.dot v.2 w.1))]

theorem stabilizer_commutes (C : V × V → Prop)
    (selforthogonal : ∀ w, C w → ∀ v, C v → hermitian D w v = (D.zero, D.zero))
    (w v : V × V) (hw : C w) (hv : C v) :
    (fun x => act D w (act D v x)) = (fun x => act D v (act D w x)) := by
  funext x
  exact hermitian_commute D w v (selforthogonal w hw v hv) x

def bx (x y : Bool) : Bool := if x then !y else y

theorem bx_exchange (x y z u : Bool) :
    bx (bx x y) (bx z u) = bx (bx x z) (bx y u) := by
  cases x <;> cases y <;> cases z <;> cases u <;> rfl

def bdot (x y : Nat → Bool) : List Nat → Bool
  | [] => false
  | i :: rest => bx (x i && y i) (bdot x y rest)

theorem bdot_symm (x y : Nat → Bool) (coords : List Nat) :
    bdot x y coords = bdot y x coords := by
  induction coords with
  | nil => rfl
  | cons i rest ih =>
    have h : (x i && y i) = (y i && x i) := by cases x i <;> cases y i <;> rfl
    simp only [bdot, h, ih]

theorem bdot_add (b x y : Nat → Bool) (coords : List Nat) :
    bdot b (fun i => bx (x i) (y i)) coords = bx (bdot b x coords) (bdot b y coords) := by
  induction coords with
  | nil => rfl
  | cons i rest ih =>
    have h : (b i && bx (x i) (y i)) = bx (b i && x i) (b i && y i) := by
      cases b i <;> cases x i <;> cases y i <;> rfl
    simp only [bdot, h, ih]
    exact bx_exchange _ _ _ _

/-- The concrete quaternary instance θ² = θ + 1. -/
def quaternary (coords : List Nat) : Data (Nat → Bool) Bool Bool where
  shift x y := fun i => bx (x i) (y i)
  swapShift := by
    intro x y z
    funext i
    change bx (bx (x i) (y i)) (z i) = bx (bx (x i) (z i)) (y i)
    cases x i <;> cases y i <;> cases z i <;> rfl
  dot x y := bdot x y coords
  symm x y := bdot_symm x y coords
  zero := false
  t := true
  s := true
  add := bx
  mul x y := x && y
  sub := bx
  subZero := by intro x y; cases x <;> cases y <;> decide
  tr x := x
  plus := bx
  exchange := bx_exchange
  traceAdd b x y := bdot_add b x y coords

theorem quaternary_commute (coords : List Nat) (w v : (Nat → Bool) × (Nat → Bool))
    (orthogonal : hermitian (quaternary coords) w v = (false, false))
    (state : (Nat → Bool) × Bool) :
    act (quaternary coords) w (act (quaternary coords) v state) =
    act (quaternary coords) v (act (quaternary coords) w state) :=
  hermitian_commute (quaternary coords) w v orthogonal state

end CodingPauli

namespace CodingDual

/- Integer numerators after clearing positive denominators. The primal and
dual scales can be different. A row is a homogeneous inequality, with a
normalization coordinate for the constant term. -/

variable {I J : Type}

def total (f : I → Int) : List I → Int
  | [] => 0
  | i :: s => f i + total f s

theorem total_zero (s : List I) : total (fun _ => 0) s = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [total, ih, Int.zero_add]

theorem total_affine (s : List I) (a : Int) {f g h : I → Int}
    (eq : ∀ i, f i = a * g i + h i) :
    total f s = a * total g s + total h s := by
  induction s with
  | nil => simp [total]
  | cons i s ih =>
    rw [total, total, total, eq i, ih, Int.mul_add]
    omega

theorem mul_swap (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

def eval (s : List J) (x c : J → Int) : Int :=
  total (fun i => x i * c i) s

theorem eval_zero (s : List J) (x : J → Int) : eval s x (fun _ => 0) = 0 := by
  simp only [eval, Int.mul_zero, total_zero]

theorem eval_affine (s : List J) (x : J → Int) (a : Int) (g h : J → Int) :
    eval s x (fun i => a * g i + h i) = a * eval s x g + eval s x h := by
  unfold eval
  apply total_affine
  intro i
  rw [Int.mul_add, mul_swap (x i) a]

theorem eval_add (s : List J) (x g h : J → Int) :
    eval s x (fun i => g i + h i) = eval s x g + eval s x h := by
  simpa only [Int.one_mul] using eval_affine s x 1 g h

theorem eval_scale (s : List J) (x : J → Int) (a : Int) (g : J → Int) :
    eval s x (fun i => a * g i) = a * eval s x g := by
  simpa only [Int.add_zero, eval_zero] using eval_affine s x a g (fun _ => 0)

theorem eval_eq (s : List J) (x f g : J → Int) (eq : ∀ i ∈ s, f i = g i) :
    eval s x f = eval s x g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change x i * f i + eval s x f = x i * g i + eval s x g
    rw [eq i (by simp), ih (fun j hj => eq j (List.mem_cons_of_mem _ hj))]

abbrev Mat (I : Type) := I → I → Int

def inner (s : List I) (A B : Mat I) : Int :=
  total (fun i => total (fun j => A i j * B i j) s) s

def rankOne (v : I → Int) : Mat I := fun i j => v i * v j

def psd (s : List I) (A : Mat I) : Prop :=
  ∀ v, 0 ≤ inner s (rankOne v) A

def gram : List (Int × (I → Int)) → Mat I
  | [] => fun _ _ => 0
  | p :: tail => fun i j => p.1 * rankOne p.2 i j + gram tail i j

theorem inner_affine (s : List I) (A B C : Mat I) (a : Int) :
    inner s A (fun i j => a * B i j + C i j) = a * inner s A B + inner s A C := by
  unfold inner
  apply total_affine
  intro i
  apply total_affine
  intro j
  rw [Int.mul_add, mul_swap (A i j) a]

theorem inner_affine_left (s : List I) (A B C : Mat I) (a : Int) :
    inner s (fun i j => a * B i j + C i j) A = a * inner s B A + inner s C A := by
  unfold inner
  apply total_affine
  intro i
  apply total_affine
  intro j
  rw [Int.add_mul, Int.mul_assoc]

/-- Pairing any primal PSD matrix with a sum of nonnegatively weighted
outer products gives a nonnegative integer. The vectors may be columns of
a denominator-cleared LDLᵀ factor with zero pivots allowed. -/
theorem ldl_pairing (s : List I) (A : Mat I) (primal : psd s A)
    (terms : List (Int × (I → Int))) (pivots : ∀ p ∈ terms, 0 ≤ p.1) :
    0 ≤ inner s (gram terms) A := by
  induction terms with
  | nil => simp only [gram, inner, Int.zero_mul, total_zero, Int.le_refl]
  | cons p tail ih =>
    rw [gram, inner_affine_left]
    exact Int.add_nonneg (Int.mul_nonneg (pivots p (by simp)) (primal p.2))
      (ih (fun q hq => pivots q (List.mem_cons_of_mem _ hq)))

structure Block (I J : Type) where
  indices : List I
  coefficient : J → Mat I
  factors : List (Int × (I → Int))

def Block.column (b : Block I J) (k : J) : Int :=
  inner b.indices (gram b.factors) (b.coefficient k)

def Block.primal (b : Block I J) (s : List J) (x : J → Int) : Mat I :=
  fun i j => eval s x (fun k => b.coefficient k i j)

theorem block_eval (b : Block I J) (s : List J) (x : J → Int) :
    eval s x b.column = inner b.indices (gram b.factors) (b.primal s x) := by
  induction s with
  | nil =>
    change 0 = inner b.indices (gram b.factors) (fun _ _ => 0)
    simp only [inner, Int.mul_zero, total_zero]
  | cons k s ih =>
    change x k * inner b.indices (gram b.factors) (b.coefficient k) + eval s x b.column =
      inner b.indices (gram b.factors) (fun i j => x k * b.coefficient k i j + b.primal s x i j)
    rw [ih, inner_affine]

def rowSum : List (Int × (J → Int)) → J → Int
  | [] => fun _ => 0
  | p :: tail => fun j => p.1 * p.2 j + rowSum tail j

def blockSum : List (Block I J) → J → Int
  | [] => fun _ => 0
  | b :: tail => fun j => b.column j + blockSum tail j

theorem rows_nonneg (s : List J) (x : J → Int) (rows : List (Int × (J → Int)))
    (valid : ∀ p ∈ rows, 0 ≤ p.1 ∧ 0 ≤ eval s x p.2) : 0 ≤ eval s x (rowSum rows) := by
  induction rows with
  | nil => simp [rowSum, eval_zero]
  | cons p tail ih =>
    have h := valid p (by simp)
    rw [rowSum, eval_affine]
    exact Int.add_nonneg (Int.mul_nonneg h.1 h.2)
      (ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)))

theorem blocks_nonneg (s : List J) (x : J → Int) (blocks : List (Block I J))
    (valid : ∀ b ∈ blocks, (∀ p ∈ b.factors, 0 ≤ p.1) ∧ psd b.indices (b.primal s x)) :
    0 ≤ eval s x (blockSum blocks) := by
  induction blocks with
  | nil => simp [blockSum, eval_zero]
  | cons b tail ih =>
    have h := valid b (by simp)
    rw [blockSum, eval_add, block_eval]
    exact Int.add_nonneg (ldl_pairing _ _ h.2 _ h.1)
      (ih (fun c hc => valid c (List.mem_cons_of_mem _ hc)))

/-- Coefficientwise weak duality. Coordinates can index pairs or triples
of distances. Each block has its own matrix index list. -/
theorem distribution_bound (s : List J) (x norm score : J → Int) (cap scale : Int)
    (rows : List (Int × (J → Int))) (blocks : List (Block I J))
    (linear : ∀ p ∈ rows, 0 ≤ p.1 ∧ 0 ≤ eval s x p.2)
    (semidefinite : ∀ b ∈ blocks, (∀ p ∈ b.factors, 0 ≤ p.1) ∧ psd b.indices (b.primal s x))
    (identity : ∀ i ∈ s, cap * norm i = scale * score i + (rowSum rows i + blockSum blocks i)) :
    scale * eval s x score ≤ cap * eval s x norm := by
  have h := eval_eq s x (fun i => cap * norm i)
    (fun i => scale * score i + (rowSum rows i + blockSum blocks i)) identity
  rw [eval_scale, eval_affine, eval_add] at h
  have hp := rows_nonneg s x rows linear
  have hq := blocks_nonneg s x blocks semidefinite
  omega

theorem round_down (scale cap mass size bound : Int)
    (positive : 0 < scale) (nonempty : 0 < mass)
    (dual : scale * (size * mass) ≤ cap * mass) (cut : cap < scale * (bound + 1)) :
    size ≤ bound := by
  by_cases h : size ≤ bound
  · exact h
  have hi := Int.mul_nonneg (Int.le_of_lt positive)
    (show 0 ≤ size - (bound + 1) by omega)
  rw [Int.mul_sub] at hi
  have strict := Int.mul_pos (show 0 < scale * size - cap by omega) nonempty
  rw [Int.sub_mul, Int.mul_assoc] at strict
  omega

end CodingDual
