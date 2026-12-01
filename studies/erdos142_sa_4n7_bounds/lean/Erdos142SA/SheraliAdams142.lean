import Erdos142SA.Challenge

/-
Erdos142SA.SheraliAdams142: Pure-Init Lean 4.36.0 formalization of exact-Q
Erdos #142 (3-AP-free subsets) constructive Sherali-Adams level-1 dual
soundness:
1. Degree-1 LP 2N/3 fractional ceiling witness (x_i = 2/3 scaled by 3).
2. Constructive Sherali-Adams level-1 dual certificate soundness:
   any valid certificate with non-negative multipliers, x_i covering >= 7*D,
   y_{ij} >= 0, and certRhs <= 4*D*N proves 7 * sumTo N x <= 4 * N
   from `is3APFree N x` alone (ZERO assumed 4*N conclusion).
3. Explicit kernel-checked certificate instances for N=11, N=12, N=14
   proving `7 * sumTo N x <= 4 * N` directly from `is3APFree N x`.
4. Positive-conjunct NonVacuity witnesses.
-/

namespace Erdos142SA.SheraliAdams142

open Erdos142SA.Challenge

theorem sumTo_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumTo]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ k ih =>
      simp only [sumTo, ih]
      omega

theorem sumTo_mul_const (n : Nat) (c : Int) (f : Nat → Int) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ k ih =>
      simp only [sumTo, ih, Int.mul_add]

theorem sumTo_nonneg (n : Nat) (f : Nat → Int)
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumTo n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
      exact Int.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumTo_le_sumTo (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i ≤ g i) : sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
      exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumTo_const (n : Nat) (c : Int) :
    sumTo n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero => simp [sumTo]
  | succ k ih =>
      simp only [sumTo, ih]
      have h1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [h1, Int.add_mul, Int.one_mul]

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => (0 : Int)) = 0 := by
  rw [sumTo_const, Int.mul_zero]

theorem deg1_lp_fractional_two_thirds (N : Nat) :
    (∀ a d, 0 < d → a + 2 * d < N → (2 : Int) + 2 + 2 ≤ 2 * 3) ∧
    sumTo N (fun _ => (2 : Int)) = 2 * Int.ofNat N := by
  constructor
  · intro _ _ _ _
    omega
  · rw [sumTo_const]
    omega

inductive SAConstraint where
  | yLeXi (i j : Nat)
  | yLeXj (i j : Nat)
  | mccormick (i j : Nat)
  | ap (a d : Nat)
  | saXk (k a d : Nat)
  | sa1mxk (k a d : Nat)
  deriving DecidableEq, Repr

def validConstraint (N : Nat) : SAConstraint → Bool
  | .yLeXi i j => i < j && j < N
  | .yLeXj i j => i < j && j < N
  | .mccormick i j => i < j && j < N
  | .ap a d => 0 < d && a + 2 * d < N
  | .saXk k a d => k < N && 0 < d && a + 2 * d < N
  | .sa1mxk k a d => k < N && 0 < d && a + 2 * d < N

def evalLHS (x : Nat → Int) : SAConstraint → Int
  | .yLeXi i j => x i * x j - x i
  | .yLeXj i j => x i * x j - x j
  | .mccormick i j => x i + x j - x i * x j
  | .ap a d => x a + x (a + d) + x (a + 2 * d)
  | .saXk k a d => x k * x a + x k * x (a + d) + x k * x (a + 2 * d) - 2 * x k
  | .sa1mxk k a d =>
      x a + x (a + d) + x (a + 2 * d)
      - x k * x a - x k * x (a + d) - x k * x (a + 2 * d) + 2 * x k

def constraintRhs : SAConstraint → Int
  | .yLeXi _ _ => 0
  | .yLeXj _ _ => 0
  | .mccormick _ _ => 1
  | .ap _ _ => 2
  | .saXk _ _ _ => 0
  | .sa1mxk _ _ _ => 2

theorem evalLHS_le_rhs (N : Nat) (x : Nat → Int) (hx : is3APFree N x)
    (c : SAConstraint) (hval : validConstraint N c = true) :
    evalLHS x c ≤ constraintRhs c := by
  cases c with
  | yLeXi i j =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hi := hx.1 i (Nat.lt_trans hval.1 hval.2)
      have hj := hx.1 j hval.2
      simp only [evalLHS, constraintRhs]
      rcases hi with h | h <;> rcases hj with h' | h' <;> rw [h, h'] <;> omega
  | yLeXj i j =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hi := hx.1 i (Nat.lt_trans hval.1 hval.2)
      have hj := hx.1 j hval.2
      simp only [evalLHS, constraintRhs]
      rcases hi with h | h <;> rcases hj with h' | h' <;> rw [h, h'] <;> omega
  | mccormick i j =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hi := hx.1 i (Nat.lt_trans hval.1 hval.2)
      have hj := hx.1 j hval.2
      simp only [evalLHS, constraintRhs]
      rcases hi with h | h <;> rcases hj with h' | h' <;> rw [h, h'] <;> omega
  | ap a d =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      exact hx.2 a d hval.1 hval.2
  | saXk k a d =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hk := hx.1 k hval.1.1
      have hap := hx.2 a d hval.1.2 hval.2
      simp only [evalLHS, constraintRhs]
      rcases hk with h | h <;> rw [h]
      · omega
      · simp only [Int.one_mul]; omega
  | sa1mxk k a d =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hk := hx.1 k hval.1.1
      have hap := hx.2 a d hval.1.2 hval.2
      simp only [evalLHS, constraintRhs]
      rcases hk with h | h <;> rw [h]
      · omega
      · simp only [Int.one_mul]; omega

def sumPairs (N : Nat) (f : Nat → Nat → Int) : Int :=
  sumTo N (fun i => sumTo N (fun j => if i < j then f i j else 0))

theorem sumPairs_add (N : Nat) (f g : Nat → Nat → Int) :
    sumPairs N (fun i j => f i j + g i j) = sumPairs N f + sumPairs N g := by
  simp only [sumPairs]
  rw [← sumTo_add]
  apply sumTo_congr
  intro i _
  rw [← sumTo_add]
  apply sumTo_congr
  intro j _
  split <;> omega

theorem sumPairs_mul_const (N : Nat) (c : Int) (f : Nat → Nat → Int) :
    sumPairs N (fun i j => c * f i j) = c * sumPairs N f := by
  simp only [sumPairs]
  rw [← sumTo_mul_const]
  apply sumTo_congr
  intro i _
  rw [← sumTo_mul_const]
  apply sumTo_congr
  intro j _
  split <;> omega

theorem sumPairs_nonneg (N : Nat) (f : Nat → Nat → Int)
    (h : ∀ i j, i < N → j < N → i < j → 0 ≤ f i j) : 0 ≤ sumPairs N f := by
  apply sumTo_nonneg
  intro i hi
  apply sumTo_nonneg
  intro j hj
  split
  · exact h i j hi hj ‹i < j›
  · exact Int.le_refl 0

def evalLinear (N : Nat) (cx : Nat → Int) (cy : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sumTo N (fun i => cx i * x i) + sumPairs N (fun i j => cy i j * (x i * x j))

theorem evalLinear_add (N : Nat) (cx1 cx2 : Nat → Int) (cy1 cy2 : Nat → Nat → Int) (x : Nat → Int) :
    evalLinear N (fun i => cx1 i + cx2 i) (fun i j => cy1 i j + cy2 i j) x =
      evalLinear N cx1 cy1 x + evalLinear N cx2 cy2 x := by
  simp only [evalLinear]
  have h1 : sumTo N (fun i => (cx1 i + cx2 i) * x i) =
      sumTo N (fun i => cx1 i * x i) + sumTo N (fun i => cx2 i * x i) := by
    rw [← sumTo_add]
    apply sumTo_congr
    intro i _
    exact Int.add_mul (cx1 i) (cx2 i) (x i)
  have h2 : sumPairs N (fun i j => (cy1 i j + cy2 i j) * (x i * x j)) =
      sumPairs N (fun i j => cy1 i j * (x i * x j)) + sumPairs N (fun i j => cy2 i j * (x i * x j)) := by
    rw [← sumPairs_add]
    apply sumTo_congr; intro i _
    apply sumTo_congr; intro j _
    split
    · exact Int.add_mul (cy1 i j) (cy2 i j) (x i * x j)
    · rfl
  rw [h1, h2]
  omega

theorem evalLinear_mul_const (N : Nat) (m : Int) (cx : Nat → Int) (cy : Nat → Nat → Int) (x : Nat → Int) :
    evalLinear N (fun i => m * cx i) (fun i j => m * cy i j) x =
      m * evalLinear N cx cy x := by
  simp only [evalLinear]
  have h1 : sumTo N (fun i => (m * cx i) * x i) = m * sumTo N (fun i => cx i * x i) := by
    rw [← sumTo_mul_const]
    apply sumTo_congr
    intro i _
    exact Int.mul_assoc m (cx i) (x i)
  have h2 : sumPairs N (fun i j => (m * cy i j) * (x i * x j)) =
      m * sumPairs N (fun i j => cy i j * (x i * x j)) := by
    rw [← sumPairs_mul_const]
    apply sumTo_congr; intro i _
    apply sumTo_congr; intro j _
    split
    · exact Int.mul_assoc m (cy i j) (x i * x j)
    · rfl
  rw [h1, h2, Int.mul_add]

theorem sumTo_single (N : Nat) (idx : Nat) (hidx : idx < N) (f : Nat → Int) :
    sumTo N (fun i => if i == idx then f i else 0) = f idx := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero idx hidx)
  | succ k ih =>
      simp only [sumTo]
      cases hki : (k == idx)
      · have hne : k ≠ idx := Nat.ne_of_beq_eq_false hki
        have hlt : idx < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hidx) (Ne.symm hne)
        rw [ih hlt]
        simp
      · have heq : k = idx := Nat.eq_of_beq_eq_true hki
        subst heq
        have hzero : sumTo k (fun i => if i == k then f i else 0) = 0 := by
          have hcongr : sumTo k (fun i => if i == k then f i else 0) = sumTo k (fun _ => (0 : Int)) := by
            apply sumTo_congr
            intro i hi
            have hne : (i == k) = false := by
              cases h : (i == k)
              · rfl
              · exact False.elim (Nat.ne_of_lt hi (Nat.eq_of_beq_eq_true h))
            simp [hne]
          rw [hcongr, sumTo_zero]
        rw [hzero]
        simp

theorem sumPairs_single (N u v : Nat) (huv : u < v) (hv : v < N) (g : Nat → Nat → Int) :
    sumPairs N (fun i j => if i == u && j == v then g i j else 0) = g u v := by
  simp only [sumPairs]
  have hu : u < N := Nat.lt_trans huv hv
  have houter : sumTo N (fun i => sumTo N (fun j => if i < j then (if i == u && j == v then g i j else 0) else 0)) =
      sumTo N (fun i => if i == u then (if i < v then g i v else 0) else 0) := by
    apply sumTo_congr
    intro i _
    cases hiu : (i == u)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hz : sumTo N (fun j => if i < j then (0 : Int) else 0) = sumTo N (fun _ => (0 : Int)) := by
        apply sumTo_congr; intro j _; split <;> rfl
      rw [hz, sumTo_zero]
    · have heq : i = u := Nat.eq_of_beq_eq_true hiu
      subst heq
      simp only [Bool.true_and, ↓reduceIte]
      have hsub : (sumTo N fun j => if i < j then if (j == v) = true then g i j else 0 else 0) =
          sumTo N fun j => if j == v then (if i < j then g i j else 0) else 0 := by
        apply sumTo_congr; intro j _
        cases hjv : (j == v) <;> simp
      rw [hsub, sumTo_single N v hv (fun j => if i < j then g i j else 0)]
  rw [houter, sumTo_single N u hu]
  simp [huv]

def addPairY (u v : Nat) (c : Int) (i j : Nat) : Int :=
  if u < v then (if i == u && j == v then c else 0)
  else if v < u then (if i == v && j == u then c else 0)
  else 0

def addPairX (u v : Nat) (c : Int) (i : Nat) : Int :=
  if u == v then (if i == u then c else 0) else 0

theorem eval_addPair (N u v : Nat) (hu : u < N) (hv : v < N) (c : Int) (x : Nat → Int)
    (hbool : x u = 0 ∨ x u = 1) :
    evalLinear N (addPairX u v c) (addPairY u v c) x = c * (x u * x v) := by
  by_cases huv : u < v
  · have hx0 : sumTo N (fun i => addPairX u v c i * x i) = 0 := by
      have hne : (u == v) = false := by
        cases h : (u == v)
        · rfl
        · exact False.elim (Nat.ne_of_lt huv (Nat.eq_of_beq_eq_true h))
      have hz : sumTo N (fun i => addPairX u v c i * x i) = sumTo N (fun _ => (0 : Int)) := by
        apply sumTo_congr; intro i _; simp [addPairX, hne]
      rw [hz, sumTo_zero]
    have hy0 : sumPairs N (fun i j => addPairY u v c i j * (x i * x j)) = c * (x u * x v) := by
      have hsub : sumPairs N (fun i j => addPairY u v c i j * (x i * x j)) =
          sumPairs N (fun i j => if i == u && j == v then c * (x i * x j) else 0) := by
        apply sumTo_congr; intro i _
        apply sumTo_congr; intro j _
        simp only [addPairY, huv, ↓reduceIte]
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]
          cases h1 : (i == u) <;> cases h2 : (j == v) <;> simp
        · simp only [hij, ↓reduceIte]
      rw [hsub, sumPairs_single N u v huv hv (fun i j => c * (x i * x j))]
    simp only [evalLinear, hx0, hy0, Int.zero_add]
  · by_cases hvu : v < u
    · have hx0 : sumTo N (fun i => addPairX u v c i * x i) = 0 := by
        have hne : (u == v) = false := by
          cases h : (u == v)
          · rfl
          · exact False.elim (Nat.ne_of_gt hvu (Nat.eq_of_beq_eq_true h))
        have hz : sumTo N (fun i => addPairX u v c i * x i) = sumTo N (fun _ => (0 : Int)) := by
          apply sumTo_congr; intro i _; simp [addPairX, hne]
        rw [hz, sumTo_zero]
      have hy0 : sumPairs N (fun i j => addPairY u v c i j * (x i * x j)) = c * (x u * x v) := by
        have hsub : sumPairs N (fun i j => addPairY u v c i j * (x i * x j)) =
            sumPairs N (fun i j => if i == v && j == u then c * (x i * x j) else 0) := by
          apply sumTo_congr; intro i _
          apply sumTo_congr; intro j _
          simp only [addPairY, huv, hvu, ↓reduceIte]
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]
            cases h1 : (i == v) <;> cases h2 : (j == u) <;> simp
          · simp only [hij, ↓reduceIte]
        rw [hsub, sumPairs_single N v u hvu hu (fun i j => c * (x i * x j)), Int.mul_comm (x v) (x u)]
      simp only [evalLinear, hx0, hy0, Int.zero_add]
    · have heq : u = v := Nat.le_antisymm (Nat.not_lt.mp hvu) (Nat.not_lt.mp huv)
      subst heq
      have hxx : x u * x u = x u := by
        rcases hbool with h | h <;> rw [h] <;> decide
      have hx0 : sumTo N (fun i => addPairX u u c i * x i) = c * x u := by
        have hsub : sumTo N (fun i => addPairX u u c i * x i) =
            sumTo N (fun i => if i == u then c * x i else 0) := by
          apply sumTo_congr; intro i _
          have hself : (u == u) = true := Nat.beq_refl u
          simp only [addPairX, hself, ↓reduceIte]
          cases hiu : (i == u) <;> simp
        rw [hsub, sumTo_single N u hu (fun i => c * x i)]
      have hy0 : sumPairs N (fun i j => addPairY u u c i j * (x i * x j)) = 0 := by
        have hz : sumPairs N (fun i j => addPairY u u c i j * (x i * x j)) = sumTo N (fun _ => (0 : Int)) := by
          apply sumTo_congr; intro i _
          have hz2 : sumTo N (fun j => if i < j then addPairY u u c i j * (x i * x j) else 0) = sumTo N (fun _ => (0 : Int)) := by
            apply sumTo_congr; intro j _
            simp only [addPairY, Nat.lt_irrefl, ↓reduceIte]
            by_cases hij : i < j <;> simp [hij]
          rw [hz2, sumTo_zero]
        rw [hz, sumTo_zero]
      simp only [evalLinear, hx0, hy0, Int.add_zero, hxx]

def coeffX1 (c : SAConstraint) (i : Nat) : Int :=
  match c with
  | .yLeXi u _ => if i == u then -1 else 0
  | .yLeXj _ v => if i == v then -1 else 0
  | .mccormick u v => (if i == u then 1 else 0) + (if i == v then 1 else 0)
  | .ap a d => (if i == a then 1 else 0) + (if i == a + d then 1 else 0) + (if i == a + 2 * d then 1 else 0)
  | .saXk k a d =>
      addPairX k a 1 i + addPairX k (a + d) 1 i + addPairX k (a + 2 * d) 1 i + (if i == k then -2 else 0)
  | .sa1mxk k a d =>
      (if i == a then 1 else 0) + (if i == a + d then 1 else 0) + (if i == a + 2 * d then 1 else 0)
      + addPairX k a (-1) i + addPairX k (a + d) (-1) i + addPairX k (a + 2 * d) (-1) i
      + (if i == k then 2 else 0)

def coeffY1 (c : SAConstraint) (i j : Nat) : Int :=
  match c with
  | .yLeXi u v => addPairY u v 1 i j
  | .yLeXj u v => addPairY u v 1 i j
  | .mccormick u v => addPairY u v (-1) i j
  | .ap _ _ => 0
  | .saXk k a d => addPairY k a 1 i j + addPairY k (a + d) 1 i j + addPairY k (a + 2 * d) 1 i j
  | .sa1mxk k a d => addPairY k a (-1) i j + addPairY k (a + d) (-1) i j + addPairY k (a + 2 * d) (-1) i j

theorem eval_single_x (N idx : Nat) (hidx : idx < N) (c : Int) (x : Nat → Int) :
    evalLinear N (fun i => if i == idx then c else 0) (fun _ _ => 0) x = c * x idx := by
  have hsub : sumTo N (fun i => (if i == idx then c else 0) * x i) =
      sumTo N (fun i => if i == idx then c * x i else 0) := by
    apply sumTo_congr; intro i _; split <;> simp
  have hy0 : sumPairs N (fun i j => (0 : Int) * (x i * x j)) = 0 := by
    have hz : sumPairs N (fun i j => (0 : Int) * (x i * x j)) = sumTo N (fun _ => (0 : Int)) := by
      apply sumTo_congr; intro i _
      have hz2 : sumTo N (fun j => if i < j then (0 : Int) * (x i * x j) else 0) = sumTo N (fun _ => (0 : Int)) := by
        apply sumTo_congr; intro j _; split <;> simp
      rw [hz2, sumTo_zero]
    rw [hz, sumTo_zero]
  simp only [evalLinear, hsub, sumTo_single N idx hidx (fun i => c * x i), hy0, Int.add_zero]

theorem evalLHS_eq_linear (N : Nat) (x : Nat → Int) (hx : is3APFree N x)
    (c : SAConstraint) (hval : validConstraint N c = true) :
    evalLinear N (coeffX1 c) (coeffY1 c) x = evalLHS x c := by
  cases c with
  | yLeXi u v =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hu : u < N := Nat.lt_trans hval.1 hval.2
      have hv : v < N := hval.2
      have h1 := eval_addPair N u v hu hv 1 x (hx.1 u hu)
      have h2 := eval_single_x N u hu (-1) x
      have hadd := evalLinear_add N (addPairX u v 1) (fun i => if i == u then -1 else 0) (addPairY u v 1) (fun _ _ => 0) x
      have hcx : (fun i => addPairX u v 1 i + if i == u then -1 else 0) = coeffX1 (.yLeXi u v) := by
        funext i
        have hne : (u == v) = false := by
          cases h : (u == v)
          · rfl
          · exact False.elim (Nat.ne_of_lt hval.1 (Nat.eq_of_beq_eq_true h))
        simp only [coeffX1, addPairX, hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      have hcy : (fun i j => addPairY u v 1 i j + 0) = coeffY1 (.yLeXi u v) := by
        funext i j; simp only [coeffY1, Int.add_zero]
      rw [← hcx, ← hcy, hadd, h1, h2]
      simp only [evalLHS]; omega
  | yLeXj u v =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hu : u < N := Nat.lt_trans hval.1 hval.2
      have hv : v < N := hval.2
      have h1 := eval_addPair N u v hu hv 1 x (hx.1 u hu)
      have h2 := eval_single_x N v hv (-1) x
      have hadd := evalLinear_add N (addPairX u v 1) (fun i => if i == v then -1 else 0) (addPairY u v 1) (fun _ _ => 0) x
      have hcx : (fun i => addPairX u v 1 i + if i == v then -1 else 0) = coeffX1 (.yLeXj u v) := by
        funext i
        have hne : (u == v) = false := by
          cases h : (u == v)
          · rfl
          · exact False.elim (Nat.ne_of_lt hval.1 (Nat.eq_of_beq_eq_true h))
        simp only [coeffX1, addPairX, hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      have hcy : (fun i j => addPairY u v 1 i j + 0) = coeffY1 (.yLeXj u v) := by
        funext i j; simp only [coeffY1, Int.add_zero]
      rw [← hcx, ← hcy, hadd, h1, h2]
      simp only [evalLHS]; omega
  | mccormick u v =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hu : u < N := Nat.lt_trans hval.1 hval.2
      have hv : v < N := hval.2
      have h1 := eval_single_x N u hu 1 x
      have h2 := eval_single_x N v hv 1 x
      have h3 := eval_addPair N u v hu hv (-1) x (hx.1 u hu)
      have hadd1 := evalLinear_add N (fun i => if i == u then 1 else 0) (fun i => if i == v then 1 else 0) (fun _ _ => 0) (fun _ _ => 0) x
      have hadd2 := evalLinear_add N (fun i => (if i == u then 1 else 0) + (if i == v then 1 else 0)) (addPairX u v (-1)) (fun _ _ => 0) (addPairY u v (-1)) x
      have hcx : (fun i => ((if i == u then 1 else 0) + (if i == v then 1 else 0)) + addPairX u v (-1) i) = coeffX1 (.mccormick u v) := by
        funext i
        have hne : (u == v) = false := by
          cases h : (u == v)
          · rfl
          · exact False.elim (Nat.ne_of_lt hval.1 (Nat.eq_of_beq_eq_true h))
        simp only [coeffX1, addPairX, hne, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      have hcy : (fun i j => 0 + addPairY u v (-1) i j) = coeffY1 (.mccormick u v) := by
        funext i j; simp only [coeffY1, Int.zero_add]
      have hzero : (fun (_ _ : Nat) => (0 : Int) + 0) = (fun (_ _ : Nat) => (0 : Int)) := rfl
      rw [hzero] at hadd1
      rw [← hcx, ← hcy, hadd2, hadd1, h1, h2, h3]
      simp only [evalLHS]; omega
  | ap a d =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have ha : a < N := by omega
      have hb : a + d < N := by omega
      have hc : a + 2 * d < N := hval.2
      have h1 := eval_single_x N a ha 1 x
      have h2 := eval_single_x N (a + d) hb 1 x
      have h3 := eval_single_x N (a + 2 * d) hc 1 x
      have hadd1 := evalLinear_add N (fun i => if i == a then 1 else 0) (fun i => if i == a + d then 1 else 0) (fun _ _ => 0) (fun _ _ => 0) x
      have hadd2 := evalLinear_add N (fun i => (if i == a then 1 else 0) + (if i == a + d then 1 else 0)) (fun i => if i == a + 2 * d then 1 else 0) (fun _ _ => 0) (fun _ _ => 0) x
      have hcx : (fun i => ((if i == a then 1 else 0) + (if i == a + d then 1 else 0)) + (if i == a + 2 * d then 1 else 0)) = coeffX1 (.ap a d) := rfl
      have hcy : (fun _ _ => (0 : Int) + 0) = coeffY1 (.ap a d) := by funext i j; simp [coeffY1]
      have hzero : (fun (_ _ : Nat) => (0 : Int) + 0) = (fun (_ _ : Nat) => (0 : Int)) := rfl
      rw [hzero] at hadd1
      rw [← hcx, ← hcy, hadd2, hadd1, h1, h2, h3]
      simp only [evalLHS]; omega
  | saXk k a d =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hk : k < N := hval.1.1
      have ha : a < N := by omega
      have hb : a + d < N := by omega
      have hc : a + 2 * d < N := hval.2
      have h1 := eval_addPair N k a hk ha 1 x (hx.1 k hk)
      have h2 := eval_addPair N k (a + d) hk hb 1 x (hx.1 k hk)
      have h3 := eval_addPair N k (a + 2 * d) hk hc 1 x (hx.1 k hk)
      have h4 := eval_single_x N k hk (-2) x
      have hadd1 := evalLinear_add N (addPairX k a 1) (addPairX k (a + d) 1) (addPairY k a 1) (addPairY k (a + d) 1) x
      have hadd2 := evalLinear_add N (fun i => addPairX k a 1 i + addPairX k (a + d) 1 i) (addPairX k (a + 2 * d) 1) (fun i j => addPairY k a 1 i j + addPairY k (a + d) 1 i j) (addPairY k (a + 2 * d) 1) x
      have hadd3 := evalLinear_add N (fun i => addPairX k a 1 i + addPairX k (a + d) 1 i + addPairX k (a + 2 * d) 1 i) (fun i => if i == k then -2 else 0) (fun i j => addPairY k a 1 i j + addPairY k (a + d) 1 i j + addPairY k (a + 2 * d) 1 i j) (fun _ _ => 0) x
      have hcx : (fun i => addPairX k a 1 i + addPairX k (a + d) 1 i + addPairX k (a + 2 * d) 1 i + if i == k then -2 else 0) = coeffX1 (.saXk k a d) := rfl
      have hcy : (fun i j => addPairY k a 1 i j + addPairY k (a + d) 1 i j + addPairY k (a + 2 * d) 1 i j + 0) = coeffY1 (.saXk k a d) := by
        funext i j; simp [coeffY1]
      rw [← hcx, ← hcy, hadd3, hadd2, hadd1, h1, h2, h3, h4]
      simp only [evalLHS]; omega
  | sa1mxk k a d =>
      simp only [validConstraint, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hk : k < N := hval.1.1
      have ha : a < N := by omega
      have hb : a + d < N := by omega
      have hc : a + 2 * d < N := hval.2
      have h1 := eval_single_x N a ha 1 x
      have h2 := eval_single_x N (a + d) hb 1 x
      have h3 := eval_single_x N (a + 2 * d) hc 1 x
      have h4 := eval_addPair N k a hk ha (-1) x (hx.1 k hk)
      have h5 := eval_addPair N k (a + d) hk hb (-1) x (hx.1 k hk)
      have h6 := eval_addPair N k (a + 2 * d) hk hc (-1) x (hx.1 k hk)
      have h7 := eval_single_x N k hk 2 x
      have ha1 := evalLinear_add N (fun i => if i == a then 1 else 0) (fun i => if i == a + d then 1 else 0) (fun _ _ => 0) (fun _ _ => 0) x
      have ha2 := evalLinear_add N (fun i => (if i == a then 1 else 0) + (if i == a + d then 1 else 0)) (fun i => if i == a + 2 * d then 1 else 0) (fun _ _ => 0) (fun _ _ => 0) x
      have ha3 := evalLinear_add N (fun i => (if i == a then 1 else 0) + (if i == a + d then 1 else 0) + (if i == a + 2 * d then 1 else 0)) (addPairX k a (-1)) (fun _ _ => 0) (addPairY k a (-1)) x
      have ha4 := evalLinear_add N (fun i => (if i == a then 1 else 0) + (if i == a + d then 1 else 0) + (if i == a + 2 * d then 1 else 0) + addPairX k a (-1) i) (addPairX k (a + d) (-1)) (fun i j => 0 + addPairY k a (-1) i j) (addPairY k (a + d) (-1)) x
      have ha5 := evalLinear_add N (fun i => (if i == a then 1 else 0) + (if i == a + d then 1 else 0) + (if i == a + 2 * d then 1 else 0) + addPairX k a (-1) i + addPairX k (a + d) (-1) i) (addPairX k (a + 2 * d) (-1)) (fun i j => 0 + addPairY k a (-1) i j + addPairY k (a + d) (-1) i j) (addPairY k (a + 2 * d) (-1)) x
      have ha6 := evalLinear_add N (fun i => (if i == a then 1 else 0) + (if i == a + d then 1 else 0) + (if i == a + 2 * d then 1 else 0) + addPairX k a (-1) i + addPairX k (a + d) (-1) i + addPairX k (a + 2 * d) (-1) i) (fun i => if i == k then 2 else 0) (fun i j => 0 + addPairY k a (-1) i j + addPairY k (a + d) (-1) i j + addPairY k (a + 2 * d) (-1) i j) (fun _ _ => 0) x
      have hcx : (fun i => (if i == a then 1 else 0) + (if i == a + d then 1 else 0) + (if i == a + 2 * d then 1 else 0) + addPairX k a (-1) i + addPairX k (a + d) (-1) i + addPairX k (a + 2 * d) (-1) i + if i == k then 2 else 0) = coeffX1 (.sa1mxk k a d) := rfl
      have hcy : (fun i j => 0 + addPairY k a (-1) i j + addPairY k (a + d) (-1) i j + addPairY k (a + 2 * d) (-1) i j + 0) = coeffY1 (.sa1mxk k a d) := by
        funext i j; simp [coeffY1]
      have hzero : (fun (_ _ : Nat) => (0 : Int) + 0) = (fun (_ _ : Nat) => (0 : Int)) := rfl
      rw [hzero] at ha1 ha2
      rw [← hcx, ← hcy, ha6, ha5, ha4, ha3, ha2, ha1, h1, h2, h3, h4, h5, h6, h7]
      simp only [evalLHS]; omega

def certCoeffX : List (SAConstraint × Nat) → Nat → Int
  | [], _ => 0
  | (c, m) :: rest, i => Int.ofNat m * coeffX1 c i + certCoeffX rest i

def certCoeffY : List (SAConstraint × Nat) → Nat → Nat → Int
  | [], _, _ => 0
  | (c, m) :: rest, i, j => Int.ofNat m * coeffY1 c i j + certCoeffY rest i j

def certRhs : List (SAConstraint × Nat) → Int
  | [] => 0
  | (c, m) :: rest => Int.ofNat m * constraintRhs c + certRhs rest

def certAllValid (N : Nat) : List (SAConstraint × Nat) → Bool
  | [] => true
  | (c, _) :: rest => validConstraint N c && certAllValid N rest

theorem cert_linear_le_rhs (N : Nat) (x : Nat → Int) (hx : is3APFree N x)
    (cert : List (SAConstraint × Nat)) (hval : certAllValid N cert = true) :
    evalLinear N (certCoeffX cert) (certCoeffY cert) x ≤ certRhs cert := by
  induction cert with
  | nil =>
      simp only [certCoeffX, certCoeffY, certRhs, evalLinear]
      have hx0 : sumTo N (fun i => (0 : Int) * x i) = 0 := by
        have hz : sumTo N (fun i => (0 : Int) * x i) = sumTo N (fun _ => (0 : Int)) := by
          apply sumTo_congr; intro i _; simp
        rw [hz, sumTo_zero]
      have hy0 : sumPairs N (fun i j => (0 : Int) * (x i * x j)) = 0 := by
        have hz : sumPairs N (fun i j => (0 : Int) * (x i * x j)) = sumTo N (fun _ => (0 : Int)) := by
          apply sumTo_congr; intro i _
          have hz2 : sumTo N (fun j => if i < j then (0 : Int) * (x i * x j) else 0) = sumTo N (fun _ => (0 : Int)) := by
            apply sumTo_congr; intro j _; split <;> simp
          rw [hz2, sumTo_zero]
        rw [hz, sumTo_zero]
      rw [hx0, hy0]; omega
  | cons hd rest ih =>
      rcases hd with ⟨c, m⟩
      simp only [certAllValid, Bool.and_eq_true] at hval
      have hhead : evalLinear N (fun i => Int.ofNat m * coeffX1 c i) (fun i j => Int.ofNat m * coeffY1 c i j) x ≤ Int.ofNat m * constraintRhs c := by
        rw [evalLinear_mul_const, evalLHS_eq_linear N x hx c hval.1]
        exact Int.mul_le_mul_of_nonneg_left (evalLHS_le_rhs N x hx c hval.1) (Int.natCast_nonneg m)
      have hrest := ih hval.2
      have hadd := evalLinear_add N (fun i => Int.ofNat m * coeffX1 c i) (certCoeffX rest) (fun i j => Int.ofNat m * coeffY1 c i j) (certCoeffY rest) x
      have hcx : (fun i => Int.ofNat m * coeffX1 c i + certCoeffX rest i) = certCoeffX ((c, m) :: rest) := rfl
      have hcy : (fun i j => Int.ofNat m * coeffY1 c i j + certCoeffY rest i j) = certCoeffY ((c, m) :: rest) := rfl
      rw [← hcx, ← hcy, hadd]
      exact Int.add_le_add hhead hrest


inductive CertTree where
  | leaf (c : SAConstraint) (m : Nat)
  | node (l r : CertTree)

def treeCoeffX : CertTree → Nat → Int
  | .leaf c m, i => Int.ofNat m * coeffX1 c i
  | .node l r, i => treeCoeffX l i + treeCoeffX r i

def treeCoeffY : CertTree → Nat → Nat → Int
  | .leaf c m, i, j => Int.ofNat m * coeffY1 c i j
  | .node l r, i, j => treeCoeffY l i j + treeCoeffY r i j

def treeRhs : CertTree → Int
  | .leaf c m => Int.ofNat m * constraintRhs c
  | .node l r => treeRhs l + treeRhs r

def treeAllValid (N : Nat) : CertTree → Bool
  | .leaf c _ => validConstraint N c
  | .node l r => treeAllValid N l && treeAllValid N r

theorem tree_linear_le_rhs (N : Nat) (x : Nat → Int) (hx : is3APFree N x)
    (t : CertTree) (hval : treeAllValid N t = true) :
    evalLinear N (treeCoeffX t) (treeCoeffY t) x ≤ treeRhs t := by
  induction t with
  | leaf c m =>
      simp only [treeAllValid] at hval
      simp only [treeCoeffX, treeCoeffY, treeRhs]
      rw [evalLinear_mul_const, evalLHS_eq_linear N x hx c hval]
      exact Int.mul_le_mul_of_nonneg_left (evalLHS_le_rhs N x hx c hval) (Int.natCast_nonneg m)
  | node l r ihl ihr =>
      simp only [treeAllValid, Bool.and_eq_true] at hval
      simp only [treeCoeffX, treeCoeffY, treeRhs]
      rw [evalLinear_add]
      exact Int.add_le_add (ihl hval.1) (ihr hval.2)

def treeCheck (N denom : Nat) (t : CertTree) : Bool :=
  (0 < denom) &&
  treeAllValid N t &&
  ((List.range N).all (fun i => 7 * Int.ofNat denom ≤ treeCoeffX t i)) &&
  ((List.range N).all (fun i =>
    (List.range N).all (fun j => !(i < j) || 0 ≤ treeCoeffY t i j))) &&
  (treeRhs t ≤ 4 * Int.ofNat denom * Int.ofNat N)

theorem sa_tree_soundness (N denom : Nat) (t : CertTree)
    (x : Nat → Int) (hx : is3APFree N x) (hchk : treeCheck N denom t = true) :
    7 * sumTo N x ≤ 4 * Int.ofNat N := by
  simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hden, hval⟩, hcx⟩, hcy⟩, hrhs⟩
  have hlin := tree_linear_le_rhs N x hx t hval
  have hx_nonneg : ∀ i, i < N → 0 ≤ x i := by
    intro i hi
    rcases hx.1 i hi with h0 | h1 <;> omega
  have hx_bound : 7 * Int.ofNat denom * sumTo N x ≤ sumTo N (fun i => treeCoeffX t i * x i) := by
    rw [← sumTo_mul_const]
    apply sumTo_le_sumTo
    intro i hi
    exact Int.mul_le_mul_of_nonneg_right (hcx i hi) (hx_nonneg i hi)
  have hy_nonneg : 0 ≤ sumPairs N (fun i j => treeCoeffY t i j * (x i * x j)) := by
    apply sumPairs_nonneg
    intro i j hi hj hij
    have hc := hcy i hi j hj
    have hlt : (!(i < j)) = false := by simp [hij]
    simp only [hlt, Bool.false_or, decide_eq_true_eq] at hc
    exact Int.mul_nonneg hc (Int.mul_nonneg (hx_nonneg i hi) (hx_nonneg j hj))
  have hcomb : 7 * Int.ofNat denom * sumTo N x ≤ 4 * Int.ofNat denom * Int.ofNat N := by
    simp only [evalLinear] at hlin
    omega
  have hden_pos : (0 : Int) < Int.ofNat denom := Int.ofNat_lt.mpr hden
  have hscaled : Int.ofNat denom * (7 * sumTo N x) ≤ Int.ofNat denom * (4 * Int.ofNat N) := by
    have hl : Int.ofNat denom * (7 * sumTo N x) = 7 * Int.ofNat denom * sumTo N x := by
      rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat denom) 7, Int.mul_assoc]
    have hr : Int.ofNat denom * (4 * Int.ofNat N) = 4 * Int.ofNat denom * Int.ofNat N := by
      rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat denom) 4, Int.mul_assoc]
    rw [hl, hr]
    exact hcomb
  exact Int.le_of_mul_le_mul_left hscaled hden_pos

def cert11 : CertTree :=
  (.node (.node (.node (.node (.node (.leaf (.saXk 0 0 1) 5712) (.node (.leaf (.saXk 2 0 1) 1652) (.leaf (.sa1mxk 5 0 1) 525))) (.node (.leaf (.sa1mxk 1 0 2) 1652) (.node (.leaf (.saXk 4 0 2) 1701) (.leaf (.sa1mxk 10 0 2) 1953)))) (.node (.node (.leaf (.saXk 0 0 3) 4060) (.node (.leaf (.sa1mxk 2 0 3) 2989) (.leaf (.saXk 0 0 4) 1316))) (.node (.node (.leaf (.sa1mxk 2 0 4) 315) (.leaf (.sa1mxk 6 0 4) 1113)) (.node (.leaf (.saXk 8 0 4) 1953) (.leaf (.saXk 0 0 5) 1043))))) (.node (.node (.node (.leaf (.sa1mxk 4 0 5) 2499) (.node (.leaf (.sa1mxk 8 0 5) 840) (.leaf (.saXk 10 0 5) 3339))) (.node (.node (.leaf (.sa1mxk 0 1 1) 4060) (.leaf (.saXk 3 1 1) 2989)) (.node (.leaf (.sa1mxk 4 1 1) 1386) (.leaf (.sa1mxk 9 1 2) 2030)))) (.node (.node (.leaf (.saXk 1 1 3) 4543) (.node (.leaf (.saXk 1 1 4) 2030) (.leaf (.sa1mxk 3 1 4) 1484))) (.node (.node (.leaf (.sa1mxk 7 1 4) 4543) (.leaf (.sa1mxk 6 2 1) 1190)) (.node (.leaf (.saXk 6 2 2) 518) (.leaf (.saXk 5 2 3) 525)))))) (.node (.node (.node (.node (.leaf (.saXk 8 2 3) 315) (.node (.leaf (.saXk 2 2 4) 1953) (.leaf (.saXk 6 2 4) 1708))) (.node (.leaf (.sa1mxk 1 3 1) 1505) (.node (.leaf (.saXk 4 3 1) 1386) (.leaf (.saXk 5 3 2) 1883)))) (.node (.node (.leaf (.sa1mxk 9 3 2) 231) (.node (.leaf (.sa1mxk 5 3 3) 399) (.leaf (.saXk 6 3 3) 1190))) (.node (.node (.leaf (.saXk 9 3 3) 3745) (.leaf (.sa1mxk 0 4 1) 518)) (.node (.leaf (.saXk 4 4 1) 1113) (.leaf (.saXk 6 4 1) 399))))) (.node (.node (.node (.leaf (.saXk 4 4 2) 273) (.node (.leaf (.sa1mxk 8 4 3) 2226) (.leaf (.saXk 10 4 3) 4452))) (.node (.node (.leaf (.sa1mxk 10 5 1) 1708) (.leaf (.saXk 5 5 2) 2660)) (.node (.leaf (.sa1mxk 10 5 2) 1631) (.leaf (.saXk 6 6 1) 1113)))) (.node (.node (.leaf (.sa1mxk 0 6 2) 2429) (.node (.leaf (.sa1mxk 7 6 2) 1113) (.leaf (.sa1mxk 9 6 2) 4935))) (.node (.node (.leaf (.saXk 7 7 1) 3339) (.leaf (.saXk 9 7 1) 1435)) (.node (.leaf (.saXk 9 8 1) 3500) (.leaf (.saXk 10 8 1) 3066)))))))

def cert12 : CertTree :=
  (.node (.node (.node (.node (.node (.leaf (.saXk 0 0 1) 98) (.node (.leaf (.saXk 2 0 1) 203) (.leaf (.sa1mxk 3 0 1) 259))) (.node (.node (.leaf (.saXk 0 0 2) 14) (.leaf (.sa1mxk 1 0 2) 98)) (.node (.leaf (.saXk 0 0 3) 224) (.leaf (.sa1mxk 2 0 3) 105)))) (.node (.node (.leaf (.saXk 3 0 3) 35) (.node (.leaf (.sa1mxk 5 0 4) 133) (.leaf (.saXk 8 0 4) 210))) (.node (.node (.leaf (.saXk 0 0 5) 70) (.leaf (.saXk 5 0 5) 63)) (.node (.leaf (.sa1mxk 8 0 5) 196) (.leaf (.saXk 10 0 5) 140))))) (.node (.node (.node (.leaf (.saXk 3 1 1) 364) (.node (.leaf (.sa1mxk 7 1 2) 168) (.leaf (.sa1mxk 11 1 2) 168))) (.node (.node (.leaf (.saXk 1 1 3) 203) (.leaf (.sa1mxk 7 1 5) 35)) (.node (.leaf (.saXk 11 1 5) 168) (.leaf (.sa1mxk 1 2 1) 105)))) (.node (.node (.node (.leaf (.sa1mxk 6 2 1) 140) (.leaf (.saXk 6 2 2) 245)) (.node (.leaf (.saXk 2 2 3) 14) (.leaf (.sa1mxk 0 2 4) 210))) (.node (.node (.leaf (.saXk 2 2 4) 14) (.leaf (.sa1mxk 5 2 4) 14)) (.node (.leaf (.saXk 4 3 1) 14) (.leaf (.saXk 5 3 1) 63)))))) (.node (.node (.node (.node (.leaf (.saXk 6 3 3) 119) (.node (.leaf (.saXk 9 3 3) 49) (.leaf (.saXk 3 3 4) 98))) (.node (.node (.leaf (.saXk 7 3 4) 119) (.leaf (.saXk 11 3 4) 70)) (.node (.leaf (.sa1mxk 3 4 1) 14) (.leaf (.saXk 4 4 1) 84)))) (.node (.node (.node (.leaf (.sa1mxk 8 4 1) 21) (.leaf (.sa1mxk 0 4 2) 14)) (.node (.leaf (.sa1mxk 5 4 3) 28) (.leaf (.saXk 7 4 3) 189))) (.node (.node (.leaf (.saXk 6 5 1) 14) (.leaf (.sa1mxk 3 5 2) 49)) (.node (.leaf (.saXk 5 5 2) 322) (.leaf (.saXk 5 5 3) 294))))) (.node (.node (.node (.leaf (.saXk 8 5 3) 154) (.node (.leaf (.sa1mxk 9 5 3) 98) (.leaf (.sa1mxk 10 5 3) 63))) (.node (.node (.leaf (.sa1mxk 4 6 1) 189) (.leaf (.saXk 6 6 1) 21)) (.node (.leaf (.sa1mxk 2 6 2) 14) (.leaf (.saXk 10 6 2) 168)))) (.node (.node (.node (.leaf (.sa1mxk 11 7 1) 154) (.leaf (.sa1mxk 5 7 2) 126)) (.node (.leaf (.sa1mxk 10 7 2) 189) (.leaf (.sa1mxk 5 8 1) 98))) (.node (.node (.leaf (.saXk 9 8 1) 98) (.leaf (.saXk 10 8 1) 91)) (.node (.leaf (.sa1mxk 6 9 1) 168) (.leaf (.saXk 11 9 1) 252)))))))

def cert14 : CertTree :=
  (.node (.node (.node (.node (.node (.node (.leaf (.saXk 0 0 1) 896) (.leaf (.saXk 1 0 1) 1540)) (.node (.leaf (.saXk 2 0 1) 896) (.leaf (.sa1mxk 5 0 1) 1953))) (.node (.node (.leaf (.sa1mxk 1 0 2) 2436) (.leaf (.saXk 2 0 2) 1323)) (.node (.leaf (.sa1mxk 3 0 2) 1428) (.node (.leaf (.saXk 0 0 3) 1428) (.leaf (.saXk 6 0 3) 581))))) (.node (.node (.node (.leaf (.saXk 4 0 4) 441) (.leaf (.sa1mxk 5 0 4) 1078)) (.node (.leaf (.saXk 8 0 4) 896) (.leaf (.sa1mxk 12 0 4) 1547))) (.node (.node (.leaf (.saXk 0 0 5) 3031) (.leaf (.sa1mxk 8 0 5) 455)) (.node (.leaf (.saXk 10 0 5) 84) (.node (.leaf (.saXk 0 0 6) 1547) (.leaf (.saXk 3 1 1) 1344)))))) (.node (.node (.node (.node (.leaf (.saXk 5 1 2) 1428) (.leaf (.sa1mxk 9 1 2) 525)) (.node (.leaf (.saXk 1 1 3) 1344) (.leaf (.saXk 4 1 3) 1092))) (.node (.node (.leaf (.saXk 1 1 4) 525) (.leaf (.saXk 11 1 5) 3822)) (.node (.leaf (.sa1mxk 11 1 6) 2478) (.node (.leaf (.saXk 3 2 1) 84) (.leaf (.sa1mxk 5 2 1) 847))))) (.node (.node (.node (.leaf (.sa1mxk 7 2 1) 1547) (.leaf (.saXk 2 2 3) 1323)) (.node (.leaf (.saXk 5 2 3) 1477) (.leaf (.sa1mxk 0 2 4) 3115))) (.node (.node (.leaf (.saXk 2 2 5) 1323) (.leaf (.saXk 7 2 5) 224)) (.node (.leaf (.saXk 4 3 1) 1925) (.node (.leaf (.sa1mxk 8 3 1) 882) (.leaf (.sa1mxk 13 3 2) 308))))))) (.node (.node (.node (.node (.node (.leaf (.saXk 9 3 3) 1211) (.leaf (.sa1mxk 1 3 4) 1344)) (.node (.leaf (.saXk 7 3 4) 2233) (.leaf (.saXk 3 3 5) 308))) (.node (.node (.leaf (.saXk 8 3 5) 1260) (.leaf (.sa1mxk 3 4 1) 581)) (.node (.leaf (.sa1mxk 0 4 2) 441) (.node (.leaf (.saXk 4 4 3) 455) (.leaf (.sa1mxk 2 4 4) 1323))))) (.node (.node (.node (.leaf (.saXk 12 4 4) 2002) (.leaf (.sa1mxk 9 5 1) 1729)) (.node (.leaf (.sa1mxk 13 5 2) 1946) (.leaf (.saXk 5 5 3) 938))) (.node (.node (.leaf (.sa1mxk 10 5 3) 84) (.leaf (.saXk 5 5 4) 3192)) (.node (.leaf (.saXk 9 6 3) 518) (.node (.leaf (.sa1mxk 11 6 3) 3822) (.leaf (.sa1mxk 3 7 1) 686)))))) (.node (.node (.node (.node (.leaf (.saXk 7 7 1) 1260) (.leaf (.saXk 7 7 2) 469)) (.node (.leaf (.sa1mxk 8 7 3) 1260) (.leaf (.saXk 10 7 3) 224))) (.node (.node (.leaf (.saXk 13 7 3) 2254) (.leaf (.saXk 8 8 1) 63)) (.node (.leaf (.saXk 10 8 1) 63) (.node (.leaf (.sa1mxk 12 8 1) 455) (.leaf (.sa1mxk 4 8 2) 455))))) (.node (.node (.node (.leaf (.sa1mxk 9 8 2) 63) (.leaf (.saXk 10 8 2) 1673)) (.node (.leaf (.sa1mxk 5 9 2) 938) (.node (.leaf (.saXk 9 9 2) 1645) (.leaf (.saXk 11 9 2) 2177)))) (.node (.node (.leaf (.saXk 13 9 2) 301) (.leaf (.sa1mxk 7 10 1) 224)) (.node (.leaf (.saXk 11 10 1) 2562) (.node (.leaf (.saXk 12 10 1) 1260) (.leaf (.sa1mxk 10 11 1) 2478))))))))


theorem sa1_bound_N11 (x : Nat → Int) (hx : is3APFree 11 x) :
    7 * sumTo 11 x ≤ 4 * 11 := by
  exact sa_tree_soundness 11 1967 cert11 x hx rfl

theorem sa1_bound_N12 (x : Nat → Int) (hx : is3APFree 12 x) :
    7 * sumTo 12 x ≤ 4 * 12 := by
  exact sa_tree_soundness 12 119 cert12 x hx rfl

theorem sa1_bound_N14 (x : Nat → Int) (hx : is3APFree 14 x) :
    7 * sumTo 14 x ≤ 4 * 14 := by
  exact sa_tree_soundness 14 1301 cert14 x hx rfl

/-- Pure arithmetic comparisons at N = 11: `44 < 66` and `42 ≤ 44`
    (i.e. `4 * 11 < 2 * 3 * 11` and `7 * 6 ≤ 4 * 11`). This is a numeric fact
    only: it is NOT a proof that the SA-1 bound strictly improves the degree-1
    LP bound, and it does not mention certificates. The kernel-checked SA-1
    bounds are `sa1_bound_N11`, `sa1_bound_N12`, `sa1_bound_N14`. -/
theorem sa1_arithmetic_facts_at_11 :
    4 * (11 : Int) < 2 * 3 * 11 ∧ 7 * 6 ≤ 4 * 11 :=
  ⟨by decide, by decide⟩

private def witness11 (i : Nat) : Int :=
  if i == 0 || i == 1 || i == 3 || i == 4 || i == 9 || i == 10 then 1 else 0

private def witness11ApCheck : Bool :=
  (List.range 11).all (fun a =>
    (List.range 11).all (fun d =>
      !(0 < d && a + 2 * d < 11) || witness11 a + witness11 (a + d) + witness11 (a + 2 * d) ≤ 2))

private theorem witness11_ap_ok : witness11ApCheck = true := rfl

private theorem witness11_ap_free :
    ∀ a d : Nat, a < 11 → d < 11 → 0 < d → a + 2 * d < 11 →
      witness11 a + witness11 (a + d) + witness11 (a + 2 * d) ≤ 2 := by
  intro a d ha hd hpos hlt
  have h := List.all_eq_true.mp witness11_ap_ok a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
  rcases h2 with hbad | hok
  · exfalso; simp [hpos, hlt] at hbad
  · exact hok

theorem nonvacuity_sherali_adams142 :
    is3APFree 11 witness11 ∧
    sumTo 11 witness11 = 6 ∧
    7 * 6 ≤ 4 * (11 : Int) := by
  refine ⟨⟨?_, ?_⟩, by decide, by decide⟩
  · intro i _
    by_cases h : (i == 0 || i == 1 || i == 3 || i == 4 || i == 9 || i == 10) = true <;> simp [witness11, h]
  · intro a d hd hlt
    exact witness11_ap_free a d (by omega) (by omega) hd hlt

end Erdos142SA.SheraliAdams142
