import Init

/-!
Exact frame identities. Compiled with Lean 4.37.1 and kernel-checked with
leanchecker --fresh (RC=0). 39 theorems, 0 sorry, 0 admit, 0 axiom,
0 native_decide, 0 unsafe.

Integer coordinates encode a common denominator. A row with squared norm L
represents the unit vector obtained by dividing by √L. The squared coherence
is bounded by B/L². Thus the statements also apply to integral representatives
whose unit normalizations are irrational. Indices are natural numbers below
explicit bounds. No analytic or floating-point primitives are used.
-/

namespace EquiangularFrames

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev Vec := Nat → Int
abbrev Matrix := Nat → Vec

def total : Nat → Vec → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_succ (n : Nat) (f : Vec) :
    total (n+1) f = total n f + f n := rfl

theorem total_congr {n : Nat} {f g : Vec} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_succ, total_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

theorem total_le {n : Nat} {f g : Vec} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

theorem total_const (n : Nat) (a : Int) :
    total n (fun _ => a) = (n : Int) * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem total_zero {n : Nat} {f : Vec} (h : ∀ i, i < n → f i = 0) :
    total n f = 0 := by
  calc
    total n f = total n (fun _ => 0) := total_congr h
    _ = 0 := by rw [total_const, Int.mul_zero]

theorem total_nonneg {n : Nat} {f : Vec} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ total n f := by
  have H : total n (fun _ => 0) ≤ total n f := total_le h
  rw [total_const, Int.mul_zero] at H
  exact H

theorem total_add (n : Nat) (f g : Vec) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ, total_succ n f, total_succ n g, ih]; omega

theorem total_sub (n : Nat) (f g : Vec) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ, total_succ n f, total_succ n g, ih]; omega

theorem total_lmul (n : Nat) (a : Int) (f : Vec) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ, total_succ n f, ih, Int.mul_add]

theorem total_rmul (n : Nat) (f : Vec) (a : Int) :
    total n (fun i => f i * a) = total n f * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ, total_succ n f, ih, Int.add_mul]

theorem total_swap (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total, total_const]
  | succ n ih =>
    rw [total_succ, ih]
    simp only [total_succ, total_add]

theorem total_rotate (n d : Nat) (f : Nat → Nat → Nat → Int) :
    total n (fun i => total d (fun r => total d (f i r))) =
    total d (fun r => total d (fun s => total n (fun i => f i r s))) := by
  rw [total_swap n d (fun i r => total d (f i r))]
  apply total_congr
  intro r _
  exact total_swap n d (fun i s => f i r s)

theorem total_pick {n i : Nat} (hi : i < n) (f : Vec) :
    total n (fun j => if j = i then f j else 0) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_succ]
    by_cases e : n = i
    · subst i
      have h : total n (fun j => if j = n then f j else 0) = 0 := by
        apply total_zero
        intro j hj
        exact if_neg (Nat.ne_of_lt hj)
      rw [h, if_pos rfl, Int.zero_add]
    · rw [if_neg e, Int.add_zero]
      exact ih (by omega)

theorem one_exception {n i : Nat} (hi : i < n) (a b : Int) :
    total n (fun j => if j = i then a else b) = a + ((n : Int)-1)*b := by
  calc
    _ = total n (fun j => (if j = i then a-b else 0) + b) := by
      apply total_congr
      intro j _
      by_cases h : j = i <;> simp [h]
    _ = _ := by
      rw [total_add, total_pick hi (fun _ => a-b), total_const]
      grind

theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hx : 0 ≤ -x := Int.neg_nonneg.mpr h
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hx hx

/-- The Cauchy inequality for the trace, via the pairwise variance identity. -/
theorem cauchy_trace (d : Nat) (f : Vec) :
    total d f * total d f ≤ (d : Int) * total d (fun r => f r * f r) := by
  have h : 0 ≤ total d (fun r => total d (fun s =>
      f r*f r + f s*f s - (2*f r)*f s)) := by
    apply total_nonneg
    intro r _
    apply total_nonneg
    intro s _
    have e : f r*f r + f s*f s - (2*f r)*f s = (f r-f s)*(f r-f s) := by grind
    rw [e]
    exact square_nonneg _
  have row (r : Nat) : total d (fun s => f r*f r + f s*f s - (2*f r)*f s) =
      (d : Int)*(f r*f r) + total d (fun s => f s*f s) - (2*f r)*total d f := by
    rw [total_sub, total_add, total_const, total_lmul]
  simp only [row] at h
  rw [total_sub, total_add, total_lmul, total_const, total_rmul, total_lmul] at h
  have e : 2 * total d f * total d f = 2 * (total d f * total d f) := by grind
  rw [e] at h
  omega

/-- Integer Gram entries of the row family. -/
def dot (d : Nat) (x y : Vec) := total d (fun r => x r*y r)
def gram (d : Nat) (X : Matrix) (i j : Nat) := dot d (X i) (X j)
def moment (n : Nat) (X : Matrix) (w : Vec) (r s : Nat) :=
  total n (fun i => w i * (X i r * X i s))

theorem dot_square (d : Nat) (x y : Vec) (a : Int) :
    a * (dot d x y * dot d x y) =
    total d (fun r => total d (fun s => a * (x r*x s) * (y r*y s))) := by
  unfold dot
  rw [← total_rmul d (fun r => x r*y r) (total d (fun s => x s*y s)),
      ← total_lmul d a (fun r => x r*y r * total d (fun s => x s*y s))]
  apply total_congr
  intro r _
  rw [← total_lmul d (x r*y r) (fun s => x s*y s),
      ← total_lmul d a (fun s => x r*y r * (x s*y s))]
  apply total_congr
  intro s _
  grind

theorem evaluate_moment (n d : Nat) (X : Matrix) (w y : Vec) :
    total n (fun i => w i * (dot d (X i) y * dot d (X i) y)) =
    total d (fun r => total d (fun s => moment n X w r s * (y r*y s))) := by
  simp only [dot_square]
  rw [total_rotate n d (fun i r s => w i * (X i r*X i s) * (y r*y s))]
  apply total_congr
  intro r _
  apply total_congr
  intro s _
  exact total_rmul n (fun i => w i * (X i r * X i s)) (y r * y s)

theorem trace_moment (n d : Nat) (X : Matrix) (w : Vec) (L : Int)
    (hnorm : ∀ i, i < n → gram d X i i = L) :
    total d (fun r => moment n X w r r) = total n w * L := by
  unfold moment
  rw [total_swap d n (fun r i => w i * (X i r * X i r)), ← total_rmul n w L]
  apply total_congr
  intro i hi
  rw [total_lmul]
  exact congrArg (fun z : Int => w i * z) (hnorm i hi)

/-- Tr(G²) equals the squared Frobenius norm of the frame operator. -/
theorem trace_square (n d : Nat) (X : Matrix) :
    total n (fun j => total n (fun i => gram d X i j * gram d X i j)) =
    total d (fun r => total d (fun s =>
      moment n X (fun _ => 1) r s * moment n X (fun _ => 1) r s)) := by
  have row (j : Nat) : total n (fun i => gram d X i j * gram d X i j) =
      total d (fun r => total d (fun s => moment n X (fun _ => 1) r s *
        (X j r * X j s))) := by
    simpa only [gram, Int.one_mul] using evaluate_moment n d X (fun _ => 1) (X j)
  simp only [row]
  rw [total_rotate n d (fun j r s => moment n X (fun _ => 1) r s * (X j r * X j s))]
  apply total_congr
  intro r _
  apply total_congr
  intro s _
  rw [total_lmul] <;> simp only [moment, Int.one_mul]

theorem diagonal_le_energy (d : Nat) (M : Matrix) :
    total d (fun r => M r r * M r r) ≤
    total d (fun r => total d (fun s => M r s * M r s)) := by
  apply total_le
  intro r hr
  have h := total_pick hr (fun s => M r s * M r s)
  rw [← h]
  apply total_le
  intro s _
  by_cases e : s = r
  · simpa only [if_pos e] using Int.le_refl (M r s * M r s)
  · rw [if_neg e]
    exact square_nonneg _

/-- Welch in cleared denominators, (n-d)L² ≤ d(n-1)B for coherence² ≤ B/L². -/
theorem welch {n d : Nat} (X : Matrix) (L B : Int) (hn : 0 < n)
    (hnorm : ∀ i, i < n → gram d X i i = L)
    (hcoh : ∀ i, i < n → ∀ j, j < n → i ≠ j →
      gram d X i j * gram d X i j ≤ B) :
    ((n : Int)-d)*(L*L) ≤ (d : Int)*((n : Int)-1)*B := by
  have bound : total n (fun j => total n (fun i => gram d X i j * gram d X i j))
      ≤ (n : Int) * (L*L + ((n : Int)-1)*B) := by
    rw [← total_const n]
    apply total_le
    intro j hj
    rw [← one_exception hj (L*L) B]
    apply total_le
    intro i hi
    by_cases e : i = j
    · subst i
      simp [hnorm j hj]
    · rw [if_neg e]
      exact hcoh i hi j hj e
  rw [trace_square] at bound
  let M := moment n X (fun _ => 1)
  have tr : total d (fun r => M r r) = (n : Int)*L := by
    simpa only [M, total_const, Int.mul_one] using trace_moment n d X (fun _ => 1) L hnorm
  have h := cauchy_trace d (fun r => M r r)
  rw [tr] at h
  have k := Int.le_trans h (Int.mul_le_mul_of_nonneg_left
    (Int.le_trans (diagonal_le_energy d M) bound) (Int.natCast_nonneg d))
  refine Int.le_of_mul_le_mul_left (a := (n : Int)) ?_ (Int.ofNat_lt.mpr hn)
  have e : (n : Int) * (((n : Int)-d)*(L*L)) - (n : Int)*((d : Int)*((n : Int)-1)*B) =
      ((n : Int)*L)*((n : Int)*L) - (d : Int)*((n : Int)*(L*L + ((n : Int)-1)*B)) := by
    grind
  apply Int.le_of_sub_nonpos
  rw [e]
  exact Int.sub_nonpos_of_le k

def fraction (a b : Int) : Rat := (a : Rat) / (b : Rat)

theorem fraction_le {a b c f : Int} (hb : 0 < b) (hf : 0 < f) (h : a*f ≤ b*c) :
    fraction a b ≤ fraction c f := by
  have bp : 0 < (b : Rat) := Rat.intCast_pos.mpr hb
  have fp : 0 < (f : Rat) := Rat.intCast_pos.mpr hf
  unfold fraction
  refine Rat.le_of_mul_le_mul_right ?_ (Rat.mul_pos bp fp)
  rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt bp),
      Rat.mul_comm (b : Rat) (f : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt fp),
      Rat.mul_comm (c : Rat) (b : Rat)]
  simpa only [Rat.intCast_mul] using Rat.intCast_le_intCast.mpr h

/-- The actual rational inequality for squared coherence. -/
theorem welch_rational {n d : Nat} (X : Matrix) (L B : Int)
    (hn : 1 < n) (hd : 0 < d) (hL : 0 < L)
    (hnorm : ∀ i, i < n → gram d X i i = L)
    (hcoh : ∀ i, i < n → ∀ j, j < n → i ≠ j →
      gram d X i j * gram d X i j ≤ B) :
    fraction ((n : Int)-d) ((d : Int)*((n : Int)-1)) ≤ fraction B (L*L) := by
  have pos : 0 < (d : Int)*((n : Int)-1) := Int.mul_pos (by omega) (by omega)
  exact fraction_le pos (Int.mul_pos hL hL) (welch X L B (by omega) hnorm hcoh)

/-! ## Independence and Gerzon's bound -/

/-- Integer linear independence is equivalent to rational independence for
integer matrices by clearing the denominators of the coefficients. -/
def Independent {α : Type} (n : Nat) (cols : List α) (A : Nat → α → Int) : Prop :=
  ∀ c : Vec, (∀ t, t ∈ cols → total n (fun i => c i * A i t) = 0) →
    ∀ i, i < n → c i = 0

/-- Eliminate a nonzero entry of the last row by cross multiplication. -/
theorem independent_length {α : Type} (n : Nat) (cols : List α) (A : Nat → α → Int)
    (h : Independent n cols A) : n ≤ cols.length := by
  induction n generalizing cols A with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have pivot : ∃ t, t ∈ cols ∧ A n t ≠ 0 := by
      apply Classical.byContradiction
      intro no
      let c : Vec := fun i => if i = n then 1 else 0
      have ann : ∀ t, t ∈ cols → total (n+1) (fun i => c i * A i t) = 0 := by
        intro t ht
        apply total_zero
        intro i _
        by_cases e : i = n
        · subst i
          have z : A n t = 0 := Classical.byContradiction (fun hn => no ⟨t,ht,hn⟩)
          rw [z, Int.mul_zero]
        · simp [c,e]
      have one := h c ann n (Nat.lt_succ_self n)
      simp [c] at one
    obtain ⟨t,ht,hp⟩ := pivot
    obtain ⟨l,r,heq⟩ := List.mem_iff_append.mp ht
    subst cols
    let B := fun (i : Nat) (u : α) => A i u * A n t - A i t * A n u
    have small : Independent n (l ++ r) B := by
      intro c hc
      let z := total n (fun i => c i * A i t)
      let b : Vec := fun i => if i = n then -z else c i * A n t
      have ann : ∀ u, u ∈ l ++ t :: r → total (n+1) (fun i => b i * A i u) = 0 := by
        intro u hu
        have hh : total n (fun i => c i * B i u) = 0 := by
          rcases List.mem_append.mp hu with h₁ | h₂
          · exact hc u (List.mem_append.mpr (.inl h₁))
          · rcases List.mem_cons.mp h₂ with he | h₃
            · subst u
              apply total_zero
              intro i _
              simp [B]
            · exact hc u (List.mem_append.mpr (.inr h₃))
        rw [total_succ]
        have extB : total n (fun i => b i * A i u) =
            total n (fun i => c i * B i u) + z * A n u := by
          unfold z
          rw [← total_rmul, ← total_add]
          apply total_congr
          intro i hi
          have ne : i ≠ n := Nat.ne_of_lt hi
          simp only [b,if_neg ne,B]
          grind
        rw [extB,hh]
        have hb : b n = -z := by simp [b]
        rw [hb]
        grind
      intro i hi
      have e := h b ann i (Nat.lt_succ_of_lt hi)
      have prod0 : c i * A n t = 0 := by simpa [b,Nat.ne_of_lt hi] using e
      exact (Int.mul_eq_zero.mp prod0).resolve_right hp
    have len := ih (l ++ r) B small
    simp only [List.length_append, List.length_cons] at len ⊢
    omega

def triangle : Nat → List (Nat × Nat)
  | 0 => []
  | d+1 => triangle d ++ (List.range (d+1)).map (fun i => (i,d))

theorem triangle_length (d : Nat) : 2*(triangle d).length = d*(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [triangle, List.length_append, List.length_map, List.length_range, Nat.mul_add, ih]
    grind

theorem triangle_mem {r s d : Nat} (hrs : r ≤ s) (hs : s < d) : (r,s) ∈ triangle d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [triangle, List.mem_append]
    by_cases e : s = d
    · subst s
      exact .inr (List.mem_map.mpr ⟨r,List.mem_range.mpr (by omega),rfl⟩)
    · exact .inl (ih (by omega))

def projectors (X : Matrix) (i : Nat) (p : Nat × Nat) := X i p.1 * X i p.2

theorem projectors_independent {n d : Nat} (X : Matrix) (L B : Int)
    (hL : L ≠ 0) (hB : B < L*L)
    (hnorm : ∀ i, i < n → gram d X i i = L)
    (heq : ∀ i, i < n → ∀ j, j < n → i ≠ j → gram d X i j * gram d X i j = B) :
    Independent n (triangle d) (projectors X) := by
  intro c hc
  have vanish : ∀ r, r < d → ∀ s, s < d → moment n X c r s = 0 := by
    intro r hr s hs
    rcases Nat.le_total r s with h | h
    · exact hc (r,s) (triangle_mem h hs)
    · have symm : moment n X c r s = moment n X c s r := by
        apply total_congr
        intro i _
        rw [Int.mul_comm (X i r) (X i s)]
      rw [symm]
      exact hc (s,r) (triangle_mem h hr)
  have trace0 : total d (fun r => moment n X c r r) = 0 :=
    total_zero (fun r hr => vanish r hr r hr)
  rw [trace_moment n d X c L hnorm] at trace0
  have sum0 : total n c = 0 := (Int.mul_eq_zero.mp trace0).resolve_right hL
  intro j hj
  have eq0 : total n (fun i => c i * (dot d (X i) (X j) * dot d (X i) (X j))) = 0 := by
    rw [evaluate_moment]
    apply total_zero
    intro r hr
    apply total_zero
    intro s hs
    rw [vanish r hr s hs, Int.zero_mul]
  have splitrow : total n (fun i => c i * (dot d (X i) (X j) * dot d (X i) (X j))) =
      total n (fun i => c i * B + (if i = j then c i * (L*L-B) else 0)) := by
    apply total_congr
    intro i hi
    change c i * (gram d X i j * gram d X i j) = _
    by_cases e : i = j
    · subst i
      rw [if_pos rfl,hnorm j hj]
      grind
    · rw [if_neg e, heq i hi j hj e, Int.add_zero]
  rw [splitrow, total_add, total_rmul, total_pick hj (fun i => c i * (L*L-B)),
    sum0, Int.zero_mul, Int.zero_add] at eq0
  exact (Int.mul_eq_zero.mp eq0).resolve_right (by omega)

/-- Twice the number of real lines is at most d(d+1). -/
theorem gerzon {n d : Nat} (X : Matrix) (L B : Int) (hL : L ≠ 0) (hB : B < L*L)
    (hnorm : ∀ i, i < n → gram d X i i = L)
    (heq : ∀ i, i < n → ∀ j, j < n → i ≠ j → gram d X i j * gram d X i j = B) :
    2*n ≤ d*(d+1) := by
  have h := projectors_independent X L B hL hB hnorm heq
  rw [← triangle_length d]
  exact Nat.mul_le_mul_left 2 (independent_length n (triangle d) (projectors X) h)

/-! ## Seidel matrices and tightness -/

def squareEntry (n : Nat) (S : Matrix) (i j : Nat) :=
  total n (fun k => S i k * S k j)

def shift (a : Int) (S : Matrix) (i j : Nat) := S i j + if i = j then a else 0

theorem shift_square {n i j : Nat} (hi : i < n) (hj : j < n) (a : Int) (S : Matrix) :
    squareEntry n (shift a S) i j =
    squareEntry n S i j + a * S i j + a * shift a S i j := by
  calc
    _ = total n (fun k => (S i k * S k j + (if k = j then a * S i k else 0)) +
        (if k = i then a * shift a S k j else 0)) := by
      apply total_congr
      intro k _
      unfold shift
      by_cases h : i = k <;> by_cases e : k = j <;> grind
    _ = _ := by
      rw [total_add, total_add, total_pick hj (fun k => a * S i k),
        total_pick hi (fun k => a * shift a S k j)] <;> rfl

/-- For the scaled Gram G = aI + S, tightness is equivalent to
(S+aI)(S-bI)=0. In the real ETF application a is reciprocal coherence. -/
theorem seidel_iff (n : Nat) (S : Matrix) (a b : Int) :
    (∀ i, i < n → ∀ j, j < n →
      squareEntry n (shift a S) i j = (a+b) * shift a S i j) ↔
    (∀ i, i < n → ∀ j, j < n →
      squareEntry n S i j + (a-b) * S i j = if i = j then a*b else 0) := by
  have eqv (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
      squareEntry n (shift a S) i j = (a+b) * shift a S i j ↔
      squareEntry n S i j + (a-b) * S i j = if i = j then a*b else 0 := by
    rw [shift_square hi hj]
    have same : squareEntry n S i j + a*S i j + a*shift a S i j - (a+b)*shift a S i j =
        squareEntry n S i j + (a-b) * S i j - (if i = j then a*b else 0) := by
      unfold shift
      by_cases e : i = j <;> grind
    omega
  exact ⟨fun h i hi j hj => (eqv i hi j hj).mp (h i hi j hj),
    fun h i hi j hj => (eqv i hi j hj).mpr (h i hi j hj)⟩

/-! ## Weyl operators

The ket (k,e) means exp(2πie/d)|k mod d⟩. Operators act on integer lifts,
and projection reduces the two labels modulo d. -/

abbrev Ket := Int × Int

def weyl (a b : Int) (v : Ket) : Ket := (v.1+a, v.2+b*v.1)
def phase (t : Int) (v : Ket) : Ket := (v.1,v.2+t)
def reduceKet (d : Int) (v : Ket) : Ket := (v.1 % d, v.2 % d)

theorem weyl_product (a b c e : Int) (v : Ket) :
    weyl a b (weyl c e v) = phase (b*c) (weyl (a+c) (b+e) v) := by
  apply Prod.ext
  · change v.1+c+a = v.1+(a+c)
    omega
  · change v.2+e*v.1+b*(v.1+c) = v.2+(b+e)*v.1+b*c
    grind

theorem weyl_projective_commutation (d a b c e : Int) (v : Ket) :
    reduceKet d (weyl a b (weyl c e v)) =
    reduceKet d (phase (b*c-e*a) (weyl c e (weyl a b v))) := by
  apply congrArg (reduceKet d)
  apply Prod.ext
  · change v.1+c+a = v.1+a+c
    omega
  · change v.2+e*v.1+b*(v.1+c) = v.2+b*v.1+e*(v.1+a)+(b*c-e*a)
    grind

/-! ## Spherical moment criterion

H k u i is the value at node i of the u-th scaled harmonic of degree k.
The constant and finite harmonic sums encode the restrictions of test
polynomials. The continuous spherical mean is their constant term. The
criterion uses exactly this decomposition, independent of the chosen basis.
-/

def weighted (n : Nat) (w f : Vec) := total n (fun i => w i * f i)

def ZeroMoments (n t : Nat) (w : Vec) (H : Nat → Nat → Vec) : Prop :=
  ∀ k, 0 < k → k ≤ t → ∀ u, weighted n w (H k u) = 0

def PolynomialExact (n t : Nat) (w : Vec) (H : Nat → Nat → Vec) : Prop :=
  ∀ (m : Nat) (deg label : Nat → Nat) (coeff : Vec) (a : Int),
    (∀ j, j < m → 0 < deg j ∧ deg j ≤ t) →
    weighted n w (fun i => a + total m (fun j => coeff j * H (deg j) (label j) i)) =
    total n w * a

theorem design_iff_zero_moments (n t : Nat) (w : Vec) (H : Nat → Nat → Vec) :
    PolynomialExact n t w H ↔ ZeroMoments n t w H := by
  constructor
  · intro h k hk ht u
    have z := h 1 (fun _ => k) (fun _ => u) (fun _ => 1) 0 (fun _ _ => ⟨hk,ht⟩)
    simpa only [weighted, total, Int.one_mul, Int.zero_add, Int.mul_zero] using z
  · intro hz m deg label coeff a hdeg
    have vanish : total n (fun i =>
        w i * total m (fun j => coeff j * H (deg j) (label j) i)) = 0 := by
      calc
        _ = total n (fun i => total m (fun j => w i * (coeff j * H (deg j) (label j) i))) := by
          apply total_congr
          intro i _
          exact (total_lmul m (w i) (fun j => coeff j * H (deg j) (label j) i)).symm
        _ = 0 := by
          rw [total_swap n m (fun i j => w i * (coeff j * H (deg j) (label j) i))]
          apply total_zero
          intro j hj
          have z := hz (deg j) (hdeg j hj).1 (hdeg j hj).2 (label j)
          calc
            _ = coeff j * weighted n w (H (deg j) (label j)) := by
              unfold weighted
              rw [← total_lmul]
              apply total_congr
              intro i _
              grind
            _ = 0 := by rw [z, Int.mul_zero]
    unfold weighted
    simp only [Int.mul_add]
    rw [total_add, vanish, Int.add_zero, total_rmul]

/-! ## Concrete certificates checked by finite reduction -/

/-- Six-line real ETF. The conference identity S² = 5I certifies
G = I + S/√5, G² = 2G and trace G = 6 using integer entries only. -/
def icosaSeidel (i j : Nat) : Int :=
  if i = j then 0 else if i = 5 ∨ j = 5 then 1
  else if (i+5-j)%5 = 1 ∨ (i+5-j)%5 = 4 then 1 else -1

theorem icosa_conference : ∀ i j : Fin 6,
    icosaSeidel i.val j.val = icosaSeidel j.val i.val ∧
    icosaSeidel i.val j.val * icosaSeidel i.val j.val =
      (if i = j then 0 else 1) ∧
    squareEntry 6 icosaSeidel i.val j.val = (if i = j then 5 else 0) := by
  decide +kernel

/-- Four equal-norm real vectors in three dimensions, scaled by √3. -/
def tetra (i k : Nat) : Int := if i = 3 ∨ i = k then 1 else -1

theorem tetra_etf : ∀ i j : Fin 4,
    gram 3 tetra i.val j.val = (if i = j then 3 else -1) ∧
    squareEntry 4 (gram 3 tetra) i.val j.val = 4 * gram 3 tetra i.val j.val := by
  decide +kernel

/-- Order 16 Seidel matrix from the folded five-cube. The five negative
neighbors of a vertex are the differences 1, 2, 4, 8, 15 under XOR. -/
def clebsch (i j : Nat) : Int :=
  let k := Nat.xor i j
  if k = 0 then 0 else if k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 15 then -1 else 1

set_option maxHeartbeats 8000000 in
/-- The scaled Gram 3I+S has diagonal 3, off-diagonal absolute value 1
and squares to eight times itself. Its trace 48 gives rank six. -/
theorem clebsch_etf : ∀ i j : Fin 16,
    shift 3 clebsch i.val j.val = shift 3 clebsch j.val i.val ∧
    (if i = j then shift 3 clebsch i.val j.val = 3
     else shift 3 clebsch i.val j.val * shift 3 clebsch i.val j.val = 1) ∧
    squareEntry 16 (shift 3 clebsch) i.val j.val = 8 * shift 3 clebsch i.val j.val := by
  decide +kernel

/-- Hesse fiducial (0,1,-1)/√2 over the Eisenstein ring.
The shift is indexed by a, the clock by b. The inner product numerator
is u + vω where ω²+ω+1=0, so its norm is u²+v²-uv. -/
def hesse (k : Nat) : Int := if k%3 = 0 then 0 else if k%3 = 1 then 1 else -1
def eisensteinRe (k : Nat) : Int := if k%3 = 0 then 1 else if k%3 = 1 then 0 else -1
def eisensteinCoeff (k : Nat) : Int := if k%3 = 0 then 0 else if k%3 = 1 then 1 else -1
def hesseOverlap (a b : Nat) : Int :=
  let u := total 3 (fun k => hesse (k+a) * hesse k * eisensteinRe (b*k))
  let v := total 3 (fun k => hesse (k+a) * hesse k * eisensteinCoeff (b*k))
  u*u + v*v - u*v

theorem hesse_sic : ∀ a b : Fin 3,
    hesseOverlap a.val b.val = (if a.val = 0 ∧ b.val = 0 then 4 else 1) := by
  decide +kernel

/-- The six signed axes in dimension three. For each monomial of degree
at most three, its sum equals six times the spherical moment. Odd
exponents vanish by reflection, and each coordinate square has mean 1/3. -/
def axisPoint (i k : Nat) : Int :=
  if i%3 = k then (if i < 3 then 1 else -1) else 0

def axisMoment (a b c : Nat) : Int :=
  total 6 (fun i => axisPoint i 0 ^ a * axisPoint i 1 ^ b * axisPoint i 2 ^ c)

theorem octahedron_design : ∀ a b c : Fin 4, a.val + b.val + c.val ≤ 3 →
    axisMoment a.val b.val c.val =
      (if a.val%2 + b.val%2 + c.val%2 ≠ 0 then 0
       else if a.val + b.val + c.val = 0 then 6 else 2) := by
  decide +kernel

end EquiangularFrames
