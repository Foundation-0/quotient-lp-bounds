import DeepCoarseGraining.RenewalRollout

/-!
# Two contractions of a chain, and why they must alternate

* `Tdet` removes states whose next state is certain, by following them to a kept state.
* `S1` merges states with equal rows. The two-sided form also asks for equal adjoint rows.
-/

namespace DeepCoarseGraining
open Mat

/-! ## The two-sided quotient is idempotent -/

section Spatial
variable {N M : Nat} {p : Fin N → Rat} {c : Fin N → Fin M}

/-- Equal rows in `P` and in its adjoint. -/
def SameLaw (p : Fin N → Rat) (P : Mat N N) (i j : Fin N) : Prop :=
  P i = P j ∧ adj p p P i = adj p p P j

/-- `c` is the partition into classes of `SameLaw`. -/
def Intrinsic (p : Fin N → Rat) (P : Mat N N) (c : Fin N → Fin M) : Prop :=
  ∀ i j, c i = c j ↔ SameLaw p P i j

/-- Averaging does nothing to a matrix whose rows agree on blocks. -/
theorem projQ_mul_of_const (hp : Pos p) (hc : Onto c) {X : Mat N N}
    (h : ∀ i j, c i = c j → X i = X j) : projQ p c ⬝ X = X := by
  apply Mat.ext; intro i j
  have e : ∀ r, projQ p c i r = if c r = c i then (bar p c (c i))⁻¹ * p r else 0 := by
    intro r
    refine Eq.trans (fsum_congr fun a => ?_) (fsum_single (c i)
      (fun a => if c r = a then (bar p c a)⁻¹ * p r else 0))
    simp only [lift, avg, aggU]
    by_cases h : c i = a
    · subst h; simp only [ite_true]; split <;> grind
    · have h' : ¬ a = c i := fun e => h e.symm
      simp only [h, h', ite_false]; grind
  have e2 : (projQ p c ⬝ X) i j = (bar p c (c i))⁻¹ * bar p c (c i) * X i j := by
    simp only [mul, e]
    rw [bar, ← fsum_mul_left, ← fsum_mul_right]
    refine fsum_congr fun r => ?_
    by_cases hr : c r = c i
    · rw [h r i hr]; simp only [hr, ite_true]
    · simp only [hr, ite_false]; grind
  have := bar_pos hp hc (c i)
  rw [e2]; grind

/-- A partition respecting `SameLaw` loses nothing: `P` is the lift of its quotient. -/
theorem lossless (hp : Pos p) (hc : Onto c) {P : Mat N N}
    (h : ∀ i j, c i = c j → SameLaw p P i j) : P = lift c ⬝ quot p c P ⬝ avg p c := by
  have h1 : projQ p c ⬝ P = P := projQ_mul_of_const hp hc fun i j e => (h i j e).1
  have h2 : projQ p c ⬝ adj p p P = adj p p P :=
    projQ_mul_of_const hp hc fun i j e => (h i j e).2
  have h3 : P ⬝ projQ p c = P := by
    have := congrArg (adj p p) h2
    rwa [adj_mul hp, adj_adj hp hp, projQ_selfAdjoint hp hc] at this
  have : projQ p c ⬝ P ⬝ projQ p c = P := by rw [h1, h3]
  rw [← this]
  simp only [quot, projQ, Mat.mul_assoc]
  simp only [← Mat.mul_assoc (avg p c) (lift c), avg_lift hp hc, one_mul]

/-- Merging states with the same two-sided law leaks nothing. -/
theorem sameLaw_leaks_zero (hp : Pos p) (hc : Onto c) {P : Mat N N}
    (h : ∀ i j, c i = c j → SameLaw p P i j) : leakA p c P = 0 ∧ leakB p c P = 0 := by
  rw [← commute_iff_leaks_zero hp hc]
  have e := lossless hp hc h
  have h1 : P ⬝ projQ p c = P := by
    have : lift c ⬝ quot p c P ⬝ avg p c ⬝ projQ p c = lift c ⬝ quot p c P ⬝ avg p c := by
      rw [Mat.mul_assoc _ (avg p c), avg_projQ hp hc]
    rwa [← e] at this
  have h2 : projQ p c ⬝ P = P := projQ_mul_of_const hp hc fun i j e => (h i j e).1
  rw [h1, h2, sub_self]

/-- **One pass is enough.** After the two-sided quotient no two blocks have the same law, so a
second pass merges nothing. -/
theorem S1_idempotent (hp : Pos p) (hc : Onto c) {P : Mat N N} (h : Intrinsic p P c)
    (a b : Fin M) : SameLaw (bar p c) (quot p c P) a b ↔ a = b := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, rfl⟩ := hc a
    obtain ⟨j, rfl⟩ := hc b
    rw [adj_quot hp hc] at h2
    have key : ∀ X : Mat N N, X = lift c ⬝ quot p c X ⬝ avg p c →
        quot p c X (c i) = quot p c X (c j) → X i = X j := by
      intro X hX hr
      have hl : ∀ i (Y : Mat M N), (lift c ⬝ Y) i = Y (c i) := fun i Y => funext fun k => by
        refine Eq.trans (fsum_congr fun a => ?_) (fsum_single (c i) (fun a => Y a k))
        simp only [lift, aggU]
        by_cases h : c i = a
        · subst h; simp only [ite_true]; grind
        · have h' : ¬ a = c i := fun e => h e.symm
          simp only [h, h', ite_false]; grind
      rw [hX, Mat.mul_assoc, hl, hl]
      funext k; simp only [mul, hr]
    have hP := lossless hp hc fun i j => (h i j).mp
    have hP' : adj p p P = lift c ⬝ quot p c (adj p p P) ⬝ avg p c :=
      lossless hp hc fun i j e => by
        have := (h i j).mp e
        exact ⟨this.2, by rw [adj_adj hp hp]; exact this.1⟩
    exact (h i j).mpr ⟨key P hP h1, key _ hP' h2⟩
  · rintro rfl; exact ⟨rfl, rfl⟩

end Spatial

/-! ## Schur complements -/

section Schur
variable {b k : Nat}

/-- Schur complement on kept states. `G` stands for the inverse of `1 - II`. -/
def schur (BB : Mat b b) (BI : Mat b k) (IB : Mat k b) (G : Mat k k) : Mat b b :=
  BB + BI ⬝ (G ⬝ IB)

/-- Sum of the powers `X^0, ..., X^(s-1)`. -/
def geom (X : Mat k k) (s : Nat) : Mat k k := msum s (pow X)

theorem geom_mul (X : Mat k k) (s : Nat) : (one k - X) ⬝ geom X s = one k - pow X s := by
  have h : ∀ s, X ⬝ geom X s + one k = geom X s + pow X s := by
    intro s
    have h1 : X ⬝ geom X s = msum s (fun i => pow X (i + 1)) := mul_msum X s _
    have h2 : ∀ (s : Nat) (f : Nat → Mat k k), msum (s + 1) f = msum s f + f s := by
      intro s
      induction s with
      | zero => intro f; apply Mat.ext; intro i j; simp only [msum, add_apply, zero_apply]; grind
      | succ s ih =>
        intro f; rw [msum, ih, msum]; apply Mat.ext; intro i j; simp only [add_apply]; grind
    have h3 : geom X (s + 1) = one k + msum s (fun i => pow X (i + 1)) := rfl
    have h4 : geom X (s + 1) = geom X s + pow X s := h2 s _
    rw [h1, ← h4, h3]; apply Mat.ext; intro i j; simp only [add_apply]; grind
  rw [sub_mul, one_mul]
  apply Mat.ext; intro i j
  have := congrFun (congrFun (h s) i) j
  simp only [add_apply, sub_apply] at *; grind

/-- When the removed block is nilpotent, the finite geometric sum is the inverse. -/
theorem nilpotent_inverse {X : Mat k k} {s : Nat} (h : pow X s = 0) :
    (one k - X) ⬝ geom X s = one k := by
  rw [geom_mul, h]; apply Mat.ext; intro i j; simp only [sub_apply, zero_apply]; grind

/-- Path following computes the Schur complement: if `E` is where removed states end up, so that
`E = IB + II E`, then `E = G IB`. -/
theorem schur_eq_follow {BB : Mat b b} {BI : Mat b k} {IB : Mat k b} {II G : Mat k k}
    (hG : G ⬝ (one k - II) = one k) {E : Mat k b} (hE : E = IB + II ⬝ E) :
    schur BB BI IB G = BB + BI ⬝ E := by
  have h : (one k - II) ⬝ E = IB := by
    rw [sub_mul, one_mul]; apply Mat.ext; intro i j
    have := congrFun (congrFun hE i) j
    simp only [add_apply, sub_apply] at *; grind
  rw [schur, ← h, ← Mat.mul_assoc G, hG, one_mul]

/-- With nothing to remove, the contraction is the identity. -/
theorem schur_none (BB : Mat b b) (BI : Mat b 0) (IB : Mat 0 b) (G : Mat 0 0) :
    schur BB BI IB G = BB := by
  apply Mat.ext; intro i j; simp only [schur, add_apply, mul, fsum]; grind

/-- Rows of the contracted chain still add to one. -/
theorem schur_row {BB : Mat b b} {BI : Mat b k} {IB : Mat k b} {II G : Mat k k}
    (hG : G ⬝ (one k - II) = one k) {u : Mat b 1} {v : Mat k 1}
    (hB : BB ⬝ u + BI ⬝ v = u) (hI : IB ⬝ u + II ⬝ v = v) : schur BB BI IB G ⬝ u = u := by
  have h : IB ⬝ u = (one k - II) ⬝ v := by
    rw [sub_mul, one_mul]; apply Mat.ext; intro i j
    have := congrFun (congrFun hI i) j
    simp only [add_apply, sub_apply] at *; grind
  rw [schur, add_mul, Mat.mul_assoc, Mat.mul_assoc, h, ← Mat.mul_assoc G, hG, one_mul, hB]

end Schur

/-! ## Subdivision -/

/-- Matrices indexed by a phase and a state. -/
def PMat (l m : Nat) := Fin l → Fin m → Fin l → Fin m → Rat

/-- Product of phase matrices. -/
def PMat.mul {l m : Nat} (X Y : PMat l m) : PMat l m :=
  fun r i s j => fsum l fun t => fsum m fun k => X r i t k * Y t k s j

/-- Power of a phase matrix. -/
def PMat.pow {l m : Nat} (X : PMat l m) : Nat → PMat l m
  | 0 => fun r i s j => if r = s ∧ i = j then 1 else 0
  | t + 1 => PMat.mul X (PMat.pow X t)

/-- Subdivision: each step of `P` becomes `l` steps, of which only the last one is random. -/
def sub (l : Nat) {m : Nat} (P : Mat m m) : PMat l m := fun r i s j =>
  if r.val + 1 = l then (if s.val = 0 then P i j else 0)
  else if s.val = r.val + 1 ∧ i = j then 1 else 0

/-- **Subdivision power law.** `l` steps of the subdivided chain are one step of `P` in each phase. -/
theorem subdivision_power {l m : Nat} (P : Mat m m) :
    (sub l P).pow l = fun r i s j => if r = s then P i j else 0 := by
  have key : ∀ k, k ≤ l → (sub l P).pow k = fun r i s j =>
      if r.val + k < l then (if s.val = r.val + k ∧ i = j then 1 else 0)
      else (if s.val + l = r.val + k then P i j else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      funext r i s j
      have := r.isLt
      simp only [PMat.pow, Nat.add_zero, this, ite_true, Fin.ext_iff, eq_comm]
    | succ k ih =>
      intro hk
      funext r i s j
      rw [PMat.pow, ih (by omega)]
      simp only [PMat.mul]
      have hr := r.isLt
      by_cases hl : r.val + 1 = l
      · have h0 : 0 < l := by omega
        refine Eq.trans (fsum_congr fun t => ?_) (Eq.trans (fsum_single (⟨0, h0⟩ : Fin l)
          (fun _ => if s.val + l = r.val + (k + 1) then P i j else 0)) ?_)
        · by_cases ht : t = ⟨0, h0⟩
          · subst ht
            simp only [sub, hl, ite_true]
            refine Eq.trans (fsum_congr fun q => ?_) (fsum_single j
              (fun q => if s.val + l = r.val + (k + 1) then P i q else 0))
            have h1 : 0 + k < l := by omega
            have h2 : (s.val + l = r.val + (k + 1)) ↔ s.val = 0 + k := by omega
            simp only [h1, ite_true, h2]
            by_cases hs : s.val = 0 + k <;> by_cases hq : q = j <;>
              simp only [hs, hq, and_self, and_false, false_and, ite_true, ite_false] <;> grind
          · have ht' : ¬ t.val = 0 := fun e => ht (Fin.ext e)
            simp only [sub, hl, ht, ht', ite_true, ite_false, Rat.zero_mul, fsum_zero]
        · have h1 : ¬ r.val + (k + 1) < l := by omega
          simp only [h1, ite_false]
      · have h0 : r.val + 1 < l := by omega
        refine Eq.trans (fsum_congr fun t => ?_) (Eq.trans (fsum_single (⟨r.val + 1, h0⟩ : Fin l)
          (fun _ => if r.val + (k + 1) < l then (if s.val = r.val + (k + 1) ∧ i = j then 1 else 0)
            else (if s.val + l = r.val + (k + 1) then P i j else 0))) rfl)
        by_cases ht : t = ⟨r.val + 1, h0⟩
        · subst ht
          simp only [sub, hl, ite_true, ite_false, true_and]
          refine Eq.trans (fsum_congr fun q => ?_) (fsum_single i
            (fun q => if r.val + (k + 1) < l then
              (if s.val = r.val + (k + 1) ∧ q = j then 1 else 0)
              else (if s.val + l = r.val + (k + 1) then P q j else 0)))
          rw [show r.val + 1 + k = r.val + (k + 1) by omega]
          by_cases hq : q = i
          · subst hq; simp only [ite_true]; grind
          · have hq' : ¬ i = q := fun e => hq e.symm
            simp only [hq, hq', ite_false]; grind
        · have ht' : ¬ t.val = r.val + 1 := fun e => ht (Fin.ext e)
          simp only [sub, hl, ht, ht', ite_false, false_and, Rat.zero_mul, fsum_zero]
  rw [key l (Nat.le_refl l)]
  funext r i s j
  have h1 : ¬ r.val + l < l := by omega
  have h2 : (s.val + l = r.val + l) ↔ r = s := by rw [Fin.ext_iff]; omega
  simp only [h1, h2, ite_false]

/-! ## Executable contractions -/

/-- A finite chain given by its rows and its invariant weights. -/
structure Chain where
  rows : List (List Rat)
  wt : List Rat
deriving DecidableEq

namespace Chain

/-- Number of states. -/
def size (C : Chain) : Nat := C.rows.length
/-- Transition probability. -/
def entry (C : Chain) (i j : Nat) : Rat := (C.rows.getD i []).getD j 0
/-- Weight of a state. -/
def w (C : Chain) (i : Nat) : Rat := C.wt.getD i 0
/-- Sum over all states. -/
def total (C : Chain) (f : Nat → Rat) : Rat := ((List.range C.size).map f).sum

/-- Rows are probability vectors, weights are positive, add to one, and are invariant. -/
def valid (C : Chain) : Bool :=
  (List.range C.size).all (fun i => (List.range C.size).all (fun j => 0 ≤ C.entry i j) &&
    C.total (C.entry i) = 1 && 0 < C.w i && C.total (fun j => C.w j * C.entry j i) = C.w i) &&
  C.total C.w = 1

/-- The next state, when it is certain. -/
def next (C : Chain) (i : Nat) : Option Nat :=
  match (List.range C.size).filter (fun j => C.entry i j != 0) with
  | [j] => some j
  | _ => none

/-- States reached by at most `k` certain steps. -/
def orbit (C : Chain) (i : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => match C.next i with
    | none => []
    | some j => j :: orbit C j k

/-- Branching states are kept, and the least state of each fully certain cycle. -/
def kept (C : Chain) (i : Nat) : Bool :=
  (C.next i).isNone || ((C.orbit i C.size).contains i && (C.orbit i C.size).all (i ≤ ·))

/-- Kept states. -/
def bnd (C : Chain) : List Nat := (List.range C.size).filter C.kept

/-- Follow certain steps to a kept state. -/
def exit (C : Chain) (i : Nat) : Nat → Nat
  | 0 => i
  | k + 1 => if C.kept i then i else match C.next i with
    | none => i
    | some j => exit C j k

/-- Temporal contraction. -/
def Tdet (C : Chain) : Chain :=
  if C.bnd.length = C.size then C else
    { rows := C.bnd.map fun a => C.bnd.map fun b =>
        C.total fun j => if C.exit j C.size = b then C.entry a j else 0
      wt := C.bnd.map fun a => C.w a / (C.bnd.map C.w).sum }

/-- Mean number of steps replaced by one contracted step. -/
def meanLen (C : Chain) : Rat := C.total C.w / (C.bnd.map C.w).sum

/-- Equal rows, and with `two` also equal adjoint rows. -/
def same (two : Bool) (C : Chain) (i j : Nat) : Bool :=
  (List.range C.size).all fun k => C.entry i k = C.entry j k &&
    (!two || C.w k * C.entry k i / C.w i = C.w k * C.entry k j / C.w j)

/-- Least state with the same law. -/
def rep (two : Bool) (C : Chain) (i : Nat) : Nat :=
  ((List.range C.size).find? (C.same two i)).getD i

/-- One representative per class. -/
def reps (two : Bool) (C : Chain) : List Nat :=
  (List.range C.size).filter fun i => C.rep two i = i

/-- Weight of the class of `a`. -/
def classWt (two : Bool) (C : Chain) (a : Nat) : Rat :=
  C.total fun i => if C.rep two i = a then C.w i else 0

/-- Quotient transition probability between classes. -/
def quotEntry (two : Bool) (C : Chain) (a b : Nat) : Rat :=
  (C.total fun i => if C.rep two i = a then
    C.w i * C.total (fun j => if C.rep two j = b then C.entry i j else 0) else 0) / C.classWt two a

/-- Spatial quotient, two-sided when `two` holds and forward-only otherwise. -/
def S1 (two : Bool) (C : Chain) : Chain :=
  if (C.reps two).length = C.size then C else
    { rows := (C.reps two).map fun a => (C.reps two).map fun b => C.quotEntry two a b
      wt := (C.reps two).map fun a => C.classWt two a }

/-- The chain is recovered from its quotient, so the quotient has no defect. -/
def lossless (two : Bool) (C : Chain) : Bool :=
  (List.range C.size).all fun i => (List.range C.size).all fun j =>
    C.entry i j = C.quotEntry two (C.rep two i) (C.rep two j) * C.w j / C.classWt two (C.rep two j)

/-- Apply `F` repeatedly. -/
def iter (F : Chain → Chain) : Nat → Chain → Chain
  | 0, C => C
  | k + 1, C => iter F k (F C)

/-- Apply `F` until nothing changes. -/
def star (F : Chain → Chain) (C : Chain) : Chain := iter F C.size C

/-- `F` either fixes a chain or makes it smaller. -/
def Shrinks (F : Chain → Chain) : Prop := ∀ C, F C = C ∨ (F C).size < C.size

theorem Tdet_shrinks : Shrinks Tdet := by
  intro C
  by_cases h : C.bnd.length = C.size
  · left; simp only [Tdet, h, ite_true]
  · right
    have h1 : C.bnd.length ≤ (List.range C.size).length := List.length_filter_le _ _
    rw [List.length_range] at h1
    have h2 : (Tdet C).size = C.bnd.length := by
      rw [Tdet]; simp only [h, ite_false]; simp only [size, List.length_map]
    omega

theorem S1_shrinks (two : Bool) : Shrinks (S1 two) := by
  intro C
  by_cases h : (C.reps two).length = C.size
  · left; simp only [S1, h, ite_true]
  · right
    have h1 : (C.reps two).length ≤ (List.range C.size).length := List.length_filter_le _ _
    rw [List.length_range] at h1
    have h2 : (S1 two C).size = (C.reps two).length := by
      rw [S1]; simp only [h, ite_false]; simp only [size, List.length_map]
    omega

/-- **Exact condition for a fixed chain**: every state is kept. -/
theorem Tdet_fixed_iff (C : Chain) : Tdet C = C ↔ C.bnd.length = C.size := by
  constructor
  · intro h
    by_cases h1 : C.bnd.length = C.size
    · exact h1
    · have h2 : (Tdet C).size = C.bnd.length := by
        rw [Tdet]; simp only [h1, ite_false]; simp only [size, List.length_map]
      rw [h] at h2; exact h2.symm
  · intro h; simp only [Tdet, h, ite_true]

theorem iter_fixed {F : Chain → Chain} {C : Chain} (h : F C = C) (k : Nat) : iter F k C = C := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, h, ih]

theorem star_fixed {F : Chain → Chain} (hF : Shrinks F) (C : Chain) : F (star F C) = star F C := by
  have key : ∀ k C, size C ≤ k → F (iter F k C) = iter F k C := by
    intro k
    induction k with
    | zero => intro C h; rcases hF C with h1 | h1
              · exact h1
              · omega
    | succ k ih =>
      intro C h
      rcases hF C with h1 | h1
      · rw [iter_fixed h1, h1]
      · exact ih (F C) (by omega)
  exact key _ C (Nat.le_refl _)

/-- **Stabilized contractions are idempotent**, for `Tdet` and both forms of `S1`. -/
theorem star_idempotent {F : Chain → Chain} (hF : Shrinks F) (C : Chain) :
    star F (star F C) = star F C :=
  iter_fixed (star_fixed hF C) _

theorem iter_add (F : Chain → Chain) (a b : Nat) (C : Chain) :
    iter F (a + b) C = iter F b (iter F a C) := by
  induction a generalizing C with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [show a + 1 + b = a + b + 1 by omega, iter, ih]; rfl

theorem star_eq {F : Chain → Chain} {C : Chain} (k : Nat) (hk : k ≤ C.size)
    (h : F (iter F k C) = iter F k C) : star F C = iter F k C := by
  rw [star, show C.size = k + (C.size - k) by omega, iter_add, iter_fixed h]

/-! ## Single passes need not be idempotent -/

/-- Two branching states joined by certain detours. -/
def sixState : Chain where
  rows := [[0, 1/2, 1/2, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0],
           [0, 0, 0, 0, 1/2, 1/2], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]
  wt := [1/4, 1/8, 1/8, 1/4, 1/8, 1/8]

/-- **One pass of `Tdet` is not idempotent in general.** Six states contract to a certain 2-cycle,
which contracts again to one state. -/
theorem Tdet_not_idempotent : sixState.valid = true ∧
    Tdet sixState = ⟨[[0, 1], [1, 0]], [1/2, 1/2]⟩ ∧
    Tdet (Tdet sixState) = ⟨[[1]], [1]⟩ ∧ Tdet (Tdet sixState) ≠ Tdet sixState := by
  decide +kernel

/-- Four states whose forward-only quotient needs two passes. -/
def fourState : Chain where
  rows := [[0, 0, 1, 0], [0, 0, 0, 1], [1/2, 1/2, 0, 0], [1/2, 1/2, 0, 0]]
  wt := [1/4, 1/4, 1/4, 1/4]

/-- **One pass of the forward-only quotient is not idempotent**, while the two-sided quotient of
the same chain merges nothing. -/
theorem S1_forward_not_idempotent : fourState.valid = true ∧
    (S1 false fourState).size = 3 ∧ (S1 false (S1 false fourState)).size = 2 ∧
    S1 true fourState = fourState := by
  decide +kernel

/-! ## The 18-state chain -/

/-- Target chain with two states. -/
def G2 : Chain := ⟨[[3/4, 1/4], [1/4, 3/4]], [1/2, 1/2]⟩

/-- Row of the 18-state chain. State `9 m + 3 r + u` is in macro state `m` and slot `r`. Here
`u = 0` is a one-letter word and `u = 1, 2` are the letters of a two-letter word. -/
def varRow (s j : Nat) : Rat :=
  let start := j % 3 != 2
  if s % 3 = 1 then (if j = s + 1 then 1 else 0)
  else if s % 9 / 3 < 2 then
    (if start && j / 3 = s / 3 + 1 then 1/2 else 0)
  else (if start && j % 9 / 3 = 0 then G2.entry (s / 9) (j / 9) / 2 else 0)

/-- Variable-length chain: two macro states, three slots, two words per slot. -/
def varG2 : Chain where
  rows := (List.range 18).map fun s => (List.range 18).map (varRow s)
  wt := (List.range 18).map fun _ => 1/18

end Chain
end DeepCoarseGraining
