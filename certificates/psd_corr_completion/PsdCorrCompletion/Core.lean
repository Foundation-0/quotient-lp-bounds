import PsdCorrCompletion.FiniteSums

/-!
# Matrices, positive semidefiniteness and sum-of-squares certificates

A *partial correlation matrix* is a matrix `M` with a mask `E` of observed cells. A *completion*
is a positive semidefinite matrix with unit diagonal that agrees with `M` on `E`. A *certificate*
that no completion exists is a weighted sum of squares `Z = ∑ w v vᵀ` with `w ≥ 0` that is zero
outside `E` and has a negative pairing with `M`.
-/

namespace PsdCorrCompletion

/-- Rational tables with `m` rows and `n` columns. -/
abbrev Rect (m n : Nat) := Fin m → Fin n → Rat
/-- Square rational matrices. -/
abbrev Mat (n : Nat) := Rect n n
/-- Rational vectors. -/
abbrev Vec (n : Nat) := Fin n → Rat
/-- Observed cells of a table. -/
abbrev RectMask (m n : Nat) := Fin m → Fin n → Bool
/-- Observed cells of a square matrix. -/
abbrev Mask (n : Nat) := RectMask n n

/-- The vector with the listed entries. -/
def vec (l : List Rat) : Vec n := fun i => l.getD i 0
/-- The matrix with the listed rows. -/
def mat (rows : List (List Rat)) : Rect m n := fun i j => (rows.getD i []).getD j 0

variable {m n k : Nat}

def IsSym (A : Mat n) : Prop := ∀ i j, A i j = A j i
def IsUnitDiag (A : Mat n) : Prop := ∀ i, A i i = 1

/-- The quadratic form `vᵀ A v`. -/
def quadForm (A : Mat n) (v : Vec n) : Rat := ∑ i, ∑ j, (v i * A i j * v j)

/-- Symmetric positive semidefinite. -/
def IsPsd (A : Mat n) : Prop := IsSym A ∧ ∀ v, 0 ≤ quadForm A v
/-- Symmetric positive definite. -/
def IsPd (A : Mat n) : Prop := IsSym A ∧ ∀ v, (∃ i, v i ≠ 0) → 0 < quadForm A v

/-- The Frobenius pairing `∑ A i j * B i j`. -/
def frobInner (A B : Rect m n) : Rat := ∑ i, ∑ j, (A i j * B i j)
/-- The squared Frobenius norm. -/
def frobNormSq (A : Rect m n) : Rat := frobInner A A
def trace (A : Mat n) : Rat := ∑ i, A i i

/-- `X` agrees with `M` on every observed cell. -/
def Agrees (E : RectMask m n) (M X : Rect m n) : Prop := ∀ i j, E i j = true → X i j = M i j
/-- `Z` is zero on every cell that is not observed. -/
def Supported (E : RectMask m n) (Z : Rect m n) : Prop := ∀ i j, E i j = false → Z i j = 0

/-- `X` is a correlation matrix that completes the observed part of `M`. -/
structure IsCompletion (E : Mask n) (M X : Mat n) : Prop where
  psd : IsPsd X
  diag : IsUnitDiag X
  agrees : Agrees E M X

/-- Some correlation matrix agrees with `M` on the observed cells. -/
def Completable (E : Mask n) (M : Mat n) : Prop := ∃ X, IsCompletion E M X
/-- Some positive definite correlation matrix agrees with `M` on the observed cells. -/
def StrictlyCompletable (E : Mask n) (M : Mat n) : Prop :=
  ∃ X, IsPd X ∧ IsUnitDiag X ∧ Agrees E M X

/-! ## Basic rules -/

theorem IsPd.isPsd {A : Mat n} (h : IsPd A) : IsPsd A := by
  refine ⟨h.1, fun v => ?_⟩
  by_cases hv : ∃ i, v i ≠ 0
  · have := h.2 v hv; grind
  · have h0 : ∀ i, v i = 0 := fun i => Classical.byContradiction fun hi => hv ⟨i, hi⟩
    have : quadForm A v = 0 := by
      refine (fsum_congr fun i => ?_).trans fsum_const_zero
      refine (fsum_congr fun j => ?_).trans fsum_const_zero
      rw [h0 i]; grind
    grind

theorem StrictlyCompletable.completable {E : Mask n} {M : Mat n}
    (h : StrictlyCompletable E M) : Completable E M :=
  let ⟨X, h1, h2, h3⟩ := h
  ⟨X, h1.isPsd, h2, h3⟩

theorem dsum_add (F G : Fin m → Fin n → Rat) :
    (∑ i, ∑ j, (F i j + G i j)) = (∑ i, ∑ j, F i j) + ∑ i, ∑ j, G i j := by
  rw [← fsum_add]; exact fsum_congr fun i => fsum_add _ _

theorem dsum_mul_left (c : Rat) (F : Fin m → Fin n → Rat) :
    (∑ i, ∑ j, (c * F i j)) = c * ∑ i, ∑ j, F i j := by
  rw [← fsum_mul_left]; exact fsum_congr fun i => fsum_mul_left _ _

theorem dsum_congr {F G : Fin m → Fin n → Rat} (h : ∀ i j, F i j = G i j) :
    (∑ i, ∑ j, F i j) = ∑ i, ∑ j, G i j := fsum_congr fun i => fsum_congr fun j => h i j

theorem frobInner_congr {A A' B B' : Rect m n} (h : ∀ i j, A i j * B i j = A' i j * B' i j) :
    frobInner A B = frobInner A' B' := dsum_congr h

theorem frobInner_add_right (Z A B : Rect m n) :
    frobInner Z (fun i j => A i j + B i j) = frobInner Z A + frobInner Z B := by
  rw [frobInner, frobInner, frobInner, ← dsum_add]
  exact dsum_congr fun i j => by grind

theorem frobInner_smul_right (c : Rat) (Z A : Rect m n) :
    frobInner Z (fun i j => c * A i j) = c * frobInner Z A := by
  rw [frobInner, frobInner, ← dsum_mul_left]
  exact dsum_congr fun i j => by grind

theorem frobNormSq_nonneg (A : Rect m n) : 0 ≤ frobNormSq A :=
  fsum_nonneg fun _ => fsum_nonneg fun _ => sq_nonneg _

theorem frobNormSq_smul (c : Rat) (A : Rect m n) :
    frobNormSq (fun i j => c * A i j) = c * c * frobNormSq A := by
  rw [frobNormSq, frobInner, frobNormSq, frobInner, ← dsum_mul_left]
  exact dsum_congr fun i j => by grind

/-- Cauchy-Schwarz for the Frobenius pairing. -/
theorem frob_cauchy_schwarz (A B : Rect m n) :
    frobInner A B * frobInner A B ≤ frobNormSq A * frobNormSq B := by
  apply discriminant
  intro t s
  have h := frobNormSq_nonneg fun i j => t * A i j + s * B i j
  have e : frobNormSq (fun i j => t * A i j + s * B i j) =
      t * t * frobNormSq A + 2 * (t * s) * frobInner A B + s * s * frobNormSq B := by
    rw [frobNormSq, frobNormSq, frobNormSq, frobInner, frobInner, frobInner, frobInner,
      ← dsum_mul_left, ← dsum_mul_left, ← dsum_mul_left, ← dsum_add, ← dsum_add]
    exact dsum_congr fun i j => by grind
  rwa [e] at h

/-- A supported certificate sees only observed cells. -/
theorem frobInner_agrees {E : RectMask m n} {Z M X : Rect m n} (hZ : Supported E Z)
    (hX : Agrees E M X) : frobInner Z X = frobInner Z M :=
  frobInner_congr fun i j => by
    cases h : E i j with
    | true => rw [hX i j h]
    | false => rw [hZ i j h]; grind

/-! ## Sums of weighted squares -/

/-- The matrix `∑ w v vᵀ` over a list of pairs `(w, v)`. -/
def sosMat : List (Rat × Vec n) → Mat n
  | [] => fun _ _ => 0
  | t :: l => fun i j => t.1 * (t.2 i * t.2 j) + sosMat l i j

/-- All weights are nonnegative. -/
def Weighted (l : List (Rat × Vec n)) : Prop := ∀ t, t ∈ l → 0 ≤ t.1

theorem frobInner_sosMat_nil (X : Mat n) : frobInner (sosMat []) X = 0 := by
  refine (fsum_congr fun i => ?_).trans fsum_const_zero
  refine (fsum_congr fun j => ?_).trans fsum_const_zero
  simp only [sosMat]; grind

theorem frobInner_sosMat_cons (t : Rat × Vec n) (l : List (Rat × Vec n)) (X : Mat n) :
    frobInner (sosMat (t :: l)) X = t.1 * quadForm X t.2 + frobInner (sosMat l) X := by
  rw [frobInner, quadForm, frobInner, ← dsum_mul_left, ← dsum_add]
  exact dsum_congr fun i j => by simp only [sosMat]; grind

/-- The pairing of a sum of squares with a positive semidefinite matrix is never negative. -/
theorem frobInner_sosMat_nonneg {l : List (Rat × Vec n)} (hl : Weighted l) {X : Mat n}
    (hX : IsPsd X) : 0 ≤ frobInner (sosMat l) X := by
  induction l with
  | nil => rw [frobInner_sosMat_nil]; grind
  | cons t l ih =>
    have h1 := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
    have h2 := Rat.mul_nonneg (hl t List.mem_cons_self) (hX.2 t.2)
    rw [frobInner_sosMat_cons]; grind

theorem quadForm_outer (v u : Vec n) :
    quadForm (fun i j => v i * v j) u = (∑ i, (v i * u i)) * ∑ i, (v i * u i) := by
  rw [quadForm, ← fsum_mul_right]
  refine fsum_congr fun i => ?_
  rw [← fsum_mul_left]
  exact fsum_congr fun j => by grind

theorem quadForm_sosMat_cons (t : Rat × Vec n) (l : List (Rat × Vec n)) (u : Vec n) :
    quadForm (sosMat (t :: l)) u =
      t.1 * ((∑ i, (t.2 i * u i)) * ∑ i, (t.2 i * u i)) + quadForm (sosMat l) u := by
  rw [← quadForm_outer, quadForm, quadForm, quadForm, ← dsum_mul_left, ← dsum_add]
  exact dsum_congr fun i j => by simp only [sosMat]; grind

/-- A sum of squares with nonnegative weights is positive semidefinite. -/
theorem sosMat_isPsd {l : List (Rat × Vec n)} (hl : Weighted l) : IsPsd (sosMat l) := by
  induction l with
  | nil =>
    refine ⟨fun _ _ => rfl, fun v => ?_⟩
    have : quadForm (sosMat []) v = 0 := by
      refine (fsum_congr fun i => ?_).trans fsum_const_zero
      refine (fsum_congr fun j => ?_).trans fsum_const_zero
      simp only [sosMat]; grind
    grind
  | cons t l ih =>
    have h := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
    refine ⟨fun i j => ?_, fun u => ?_⟩
    · have := h.1 i j
      simp only [sosMat]; grind
    · have h1 := Rat.mul_nonneg (hl t List.mem_cons_self) (sq_nonneg (∑ i, (t.2 i * u i)))
      have h2 := h.2 u
      rw [quadForm_sosMat_cons]; grind

/-! ## What a certificate proves -/

/-- **Certificates refute completions.** If `Z = ∑ w v vᵀ` has nonnegative weights, is zero off the
observed cells and pairs negatively with `M`, no matrix that agrees with `M` there is positive
semidefinite. -/
theorem sos_dual_infeasibility {E : Mask n} {l : List (Rat × Vec n)} (hl : Weighted l)
    (hZ : Supported E (sosMat l)) {M : Mat n} (hneg : frobInner (sosMat l) M < 0) {X : Mat n}
    (hX : Agrees E M X) : ¬ IsPsd X := fun h => by
  have h1 := frobInner_sosMat_nonneg hl h
  rw [frobInner_agrees hZ hX] at h1
  grind

theorem not_completable {E : Mask n} {l : List (Rat × Vec n)} (hl : Weighted l)
    (hZ : Supported E (sosMat l)) {M : Mat n} (hneg : frobInner (sosMat l) M < 0) :
    ¬ Completable E M := fun ⟨_, h⟩ => sos_dual_infeasibility hl hZ hneg h.agrees h.psd

/-- The off-diagonal part. -/
def offDiag (A : Mat n) : Mat n := fun i j => if i = j then 0 else A i j
/-- The part of a table on the observed cells. -/
def onMask (E : RectMask m n) (A : Rect m n) : Rect m n := fun i j => if E i j then A i j else 0
/-- `I + s (M - I)` off the diagonal: every off-diagonal entry is multiplied by `s`. -/
def shrink (s : Rat) (M : Mat n) : Mat n := fun i j => if i = j then M i j else s * M i j

theorem frobInner_split_diag (Z A : Mat n) :
    frobInner Z A = (∑ i, (Z i i * A i i)) + frobInner (offDiag Z) A := by
  have h : ∀ i : Fin n, (∑ j, (Z i j * A i j)) =
      Z i i * A i i + ∑ j, (offDiag Z i j * A i j) := fun i => by
    have h1 : ∀ {p : Nat} (q : Fin p) (g : Fin p → Rat),
        fsum g = g q + ∑ j, (if q = j then 0 else g j) := by
      intro p q g
      induction p with
      | zero => exact q.elim0
      | succ p ih =>
        rw [fsum_succ, fsum_succ]
        refine Fin.lastCases ?_ (fun q => ?_) q
        · have : (∑ i : Fin p, (if Fin.last p = i.castSucc then 0 else g i.castSucc)) =
              ∑ i : Fin p, g i.castSucc := fsum_congr fun i => by
            have : Fin.last p ≠ i.castSucc := fun h => by
              have := congrArg Fin.val h
              have := i.isLt
              simp at *; omega
            simp only [this, ite_false]
          rw [this]; simp only [ite_true]; grind
        · have e := ih q fun i => g i.castSucc
          have h2 : q.castSucc ≠ Fin.last p := fun h => by
            have := congrArg Fin.val h
            have := q.isLt
            simp at *; omega
          simp only [Fin.castSucc_inj, h2, ite_false]
          grind
    rw [h1 i fun j => Z i j * A i j]
    congr 1
    refine fsum_congr fun j => ?_
    by_cases h2 : i = j
    · simp only [offDiag, h2, ite_true]; grind
    · simp only [offDiag, h2, ite_false]
  rw [frobInner, frobInner, ← fsum_add]
  exact fsum_congr h

theorem frobInner_unitDiag {A : Mat n} (hA : IsUnitDiag A) (Z : Mat n) :
    frobInner Z A = trace Z + frobInner (offDiag Z) A := by
  rw [frobInner_split_diag, trace]
  congr 1
  exact fsum_congr fun i => by rw [hA i]; grind

/-- **Distance and shrinkage bounds.** Let `Z` be a certificate against `M`.
(a) Every completion of the mask by a correlation matrix `X` differs from `M` on the observed
off-diagonal cells by at least `⟨Z, M⟩² / ‖Z_off‖²` in squared Frobenius norm.
(b) If the off-diagonal entries multiplied by `s` can be completed, then
`s (tr Z - ⟨Z, M⟩) ≤ tr Z`. -/
theorem dual_frob_and_shrinkage_bounds {E : Mask n} {l : List (Rat × Vec n)} (hl : Weighted l)
    (hZ : Supported E (sosMat l)) {M : Mat n} (hM : IsUnitDiag M)
    (hneg : frobInner (sosMat l) M < 0) :
    (∀ X, IsPsd X → IsUnitDiag X →
      frobInner (sosMat l) M * frobInner (sosMat l) M ≤
        frobNormSq (offDiag (sosMat l)) *
          frobNormSq (onMask E (offDiag fun i j => X i j - M i j))) ∧
      ∀ s, Completable E (shrink s M) →
        s * (trace (sosMat l) - frobInner (sosMat l) M) ≤ trace (sosMat l) := by
  refine ⟨fun X hX hX1 => ?_, fun s ⟨Y, hY⟩ => ?_⟩
  · have h1 := frobInner_sosMat_nonneg hl hX
    have h2 := frobInner_unitDiag hX1 (sosMat l)
    have h3 := frobInner_unitDiag hM (sosMat l)
    have h4 : frobInner (offDiag (sosMat l)) X = frobInner (offDiag (sosMat l)) M +
        frobInner (offDiag (sosMat l)) (onMask E (offDiag fun i j => X i j - M i j)) := by
      rw [← frobInner_add_right]
      refine frobInner_congr fun i j => ?_
      by_cases h : i = j
      · simp only [offDiag, h, ite_true]; grind
      · cases he : E i j with
        | true => simp only [offDiag, onMask, h, he, ite_true, ite_false]; grind
        | false => simp only [offDiag, h, ite_false, hZ i j he]; grind
    have h5 := frob_cauchy_schwarz (offDiag (sosMat l))
      (onMask E (offDiag fun i j => X i j - M i j))
    have h6 := sq_le_sq (x := -frobInner (sosMat l) M) (by grind)
      (show _ ≤ frobInner (offDiag (sosMat l)) (onMask E (offDiag fun i j => X i j - M i j)) by
        grind)
    grind
  · have h1 := frobInner_sosMat_nonneg hl hY.psd
    rw [frobInner_agrees hZ hY.agrees] at h1
    have h2 : IsUnitDiag (shrink s M) := fun i => by simp only [shrink, ite_true]; exact hM i
    have h3 := frobInner_unitDiag h2 (sosMat l)
    have h4 := frobInner_unitDiag hM (sosMat l)
    have h5 : frobInner (offDiag (sosMat l)) (shrink s M) =
        s * frobInner (offDiag (sosMat l)) M := by
      rw [← frobInner_smul_right]
      refine frobInner_congr fun i j => ?_
      by_cases h : i = j
      · simp only [offDiag, h, ite_true]; grind
      · simp only [offDiag, shrink, h, ite_false]
    rw [h3, h5] at h1
    rw [h4]; grind

/-! ## Principal submatrices -/

/-- The matrix on the selected indices. -/
def pick {α : Type} (A : Fin n → Fin n → α) (f : Fin k → Fin n) : Fin k → Fin k → α :=
  fun i j => A (f i) (f j)

/-- All indices except `a`, in order. -/
def skip (a : Fin (n + 1)) (i : Fin n) : Fin (n + 1) := if i.1 < a.1 then i.castSucc else i.succ

/-- The index triple `a, b, c`. -/
def triple (a b c : Fin n) : Fin 3 → Fin n := fun i => if i = 0 then a else if i = 1 then b else c

theorem pick_isSym {A : Mat n} (hA : IsSym A) (f : Fin k → Fin n) : IsSym (pick A f) :=
  fun _ _ => hA _ _
theorem pick_isUnitDiag {A : Mat n} (hA : IsUnitDiag A) (f : Fin k → Fin n) :
    IsUnitDiag (pick A f) := fun _ => hA _
theorem pick_agrees {E : Mask n} {M X : Mat n} (h : Agrees E M X) (f : Fin k → Fin n) :
    Agrees (pick E f) (pick M f) (pick X f) := fun _ _ he => h _ _ he

/-- The unit-diagonal matrix of order three with entries `e = (0,1)`, `f = (0,2)`, `g = (1,2)`. -/
def tri3 (e f g : Rat) : Mat 3 := mat [[1, e, f], [e, 1, g], [f, g, 1]]

theorem quadForm_tri3 (e f g : Rat) (v : Vec 3) :
    quadForm (tri3 e f g) v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 +
      2 * (e * v 0 * v 1 + f * v 0 * v 2 + g * v 1 * v 2) := by
  simp [quadForm, fsum_three, tri3, mat]; grind
theorem tri3_isSym (e f g : Rat) : IsSym (tri3 e f g) := by
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> rfl
theorem tri3_isUnitDiag (e f g : Rat) : IsUnitDiag (tri3 e f g) := by
  refine fin3 ?_ ?_ ?_ <;> rfl

/-! ## Block matrices -/

/-- The symmetric matrix with diagonal blocks `A`, `B` and off-diagonal block `X`. -/
def block (A : Mat m) (X : Rect m n) (B : Mat n) : Mat (m + n) := fun i j =>
  Fin.addCases (motive := fun _ => Rat)
    (fun i => Fin.addCases (motive := fun _ => Rat) (fun j => A i j) (fun j => X i j) j)
    (fun i => Fin.addCases (motive := fun _ => Rat) (fun j => X j i) (fun j => B i j) j) i

/-- Both diagonal blocks are observed, and the off-diagonal block on `W`. -/
def blockMask (W : RectMask m n) : Mask (m + n) := fun i j =>
  Fin.addCases (motive := fun _ => Bool)
    (fun i => Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun j => W i j) j)
    (fun i => Fin.addCases (motive := fun _ => Bool) (fun j => W j i) (fun _ => true) j) i

/-- The upper right block. -/
def cross (Z : Mat (m + n)) : Rect m n := fun i j => Z (Fin.castAdd n i) (Fin.natAdd m j)

/-- Two vectors placed one after the other. -/
def join (u : Vec m) (v : Vec n) : Vec (m + n) :=
  fun i => Fin.addCases (motive := fun _ => Rat) u v i

section
variable (A : Mat m) (X : Rect m n) (B : Mat n) (W : RectMask m n) (u : Vec m) (v : Vec n)

@[simp] theorem block_ll (i j : Fin m) :
    block A X B (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by simp [block]
@[simp] theorem block_lr (i : Fin m) (j : Fin n) :
    block A X B (Fin.castAdd n i) (Fin.natAdd m j) = X i j := by simp [block]
@[simp] theorem block_rl (i : Fin n) (j : Fin m) :
    block A X B (Fin.natAdd m i) (Fin.castAdd n j) = X j i := by simp [block]
@[simp] theorem block_rr (i j : Fin n) :
    block A X B (Fin.natAdd m i) (Fin.natAdd m j) = B i j := by simp [block]
@[simp] theorem blockMask_ll (i j : Fin m) :
    blockMask W (Fin.castAdd n i) (Fin.castAdd n j) = true := by simp [blockMask]
@[simp] theorem blockMask_lr (i : Fin m) (j : Fin n) :
    blockMask W (Fin.castAdd n i) (Fin.natAdd m j) = W i j := by simp [blockMask]
@[simp] theorem blockMask_rl (i : Fin n) (j : Fin m) :
    blockMask W (Fin.natAdd m i) (Fin.castAdd n j) = W j i := by simp [blockMask]
@[simp] theorem blockMask_rr (i j : Fin n) :
    blockMask W (Fin.natAdd m i) (Fin.natAdd m j) = true := by simp [blockMask]
@[simp] theorem join_l (i : Fin m) : join u v (Fin.castAdd n i) = u i := by simp [join]
@[simp] theorem join_r (j : Fin n) : join u v (Fin.natAdd m j) = v j := by simp [join]

/-- `uᵀ X v`. -/
def bilin (u : Vec m) (X : Rect m n) (v : Vec n) : Rat := ∑ i, ∑ j, (u i * X i j * v j)

theorem quadForm_block (w : Vec (m + n)) :
    quadForm (block A X B) w =
      quadForm A (fun i => w (Fin.castAdd n i)) +
        2 * bilin (fun i => w (Fin.castAdd n i)) X (fun j => w (Fin.natAdd m j)) +
          quadForm B (fun j => w (Fin.natAdd m j)) := by
  have h1 : quadForm (block A X B) w =
      (quadForm A (fun i => w (Fin.castAdd n i)) +
        bilin (fun i => w (Fin.castAdd n i)) X (fun j => w (Fin.natAdd m j))) +
      ((∑ j : Fin n, ∑ i : Fin m, (w (Fin.natAdd m j) * X i j * w (Fin.castAdd n i))) +
        quadForm B (fun j => w (Fin.natAdd m j))) := by
    rw [quadForm, fsum_split, quadForm, bilin, quadForm, ← fsum_add, ← fsum_add]
    congr 1
    · exact fsum_congr fun i => by rw [fsum_split]; simp only [block_ll, block_lr]
    · exact fsum_congr fun i => by rw [fsum_split]; simp only [block_rl, block_rr]
  have h2 : (∑ j : Fin n, ∑ i : Fin m, (w (Fin.natAdd m j) * X i j * w (Fin.castAdd n i))) =
      bilin (fun i => w (Fin.castAdd n i)) X (fun j => w (Fin.natAdd m j)) := by
    rw [fsum_comm, bilin]
    exact dsum_congr fun i j => by grind
  rw [h1, h2]; grind

theorem quadForm_block_join :
    quadForm (block A X B) (join u v) = quadForm A u + 2 * bilin u X v + quadForm B v := by
  rw [quadForm_block]; simp only [join_l, join_r]

/-- Pairing with a block matrix, block by block. -/
theorem frobInner_block {Z : Mat (m + n)} (hZ : IsSym Z) :
    frobInner Z (block A X B) =
      frobInner (fun i j => Z (Fin.castAdd n i) (Fin.castAdd n j)) A +
        2 * frobInner (cross Z) X +
          frobInner (fun i j => Z (Fin.natAdd m i) (Fin.natAdd m j)) B := by
  have h1 : frobInner Z (block A X B) =
      (frobInner (fun i j => Z (Fin.castAdd n i) (Fin.castAdd n j)) A + frobInner (cross Z) X) +
      ((∑ j : Fin n, ∑ i : Fin m, (Z (Fin.natAdd m j) (Fin.castAdd n i) * X i j)) +
        frobInner (fun i j => Z (Fin.natAdd m i) (Fin.natAdd m j)) B) := by
    rw [frobInner, fsum_split, frobInner, frobInner, frobInner, ← fsum_add, ← fsum_add]
    congr 1
    · exact fsum_congr fun i => by rw [fsum_split]; simp only [block_ll, block_lr, cross]
    · exact fsum_congr fun i => by rw [fsum_split]; simp only [block_rl, block_rr]
  have h2 : (∑ j : Fin n, ∑ i : Fin m, (Z (Fin.natAdd m j) (Fin.castAdd n i) * X i j)) =
      frobInner (cross Z) X := by
    rw [fsum_comm, frobInner]
    exact dsum_congr fun i j => by rw [hZ]; rfl
  rw [h1, h2]; grind

end

theorem forall_block {P : Fin (m + n) → Fin (m + n) → Prop}
    (h1 : ∀ i j : Fin m, P (Fin.castAdd n i) (Fin.castAdd n j))
    (h2 : ∀ (i : Fin m) (j : Fin n), P (Fin.castAdd n i) (Fin.natAdd m j))
    (h3 : ∀ (i : Fin n) (j : Fin m), P (Fin.natAdd m i) (Fin.castAdd n j))
    (h4 : ∀ i j : Fin n, P (Fin.natAdd m i) (Fin.natAdd m j)) : ∀ i j, P i j := fun i j =>
  Fin.addCases (motive := fun i => P i j)
    (fun i => Fin.addCases (motive := fun j => P _ j) (h1 i) (h2 i) j)
    (fun i => Fin.addCases (motive := fun j => P _ j) (h3 i) (h4 i) j) i

theorem block_isSym {A : Mat m} {B : Mat n} (hA : IsSym A) (hB : IsSym B) (X : Rect m n) :
    IsSym (block A X B) :=
  forall_block (fun i j => by simp only [block_ll]; exact hA i j) (fun i j => by simp)
    (fun i j => by simp) (fun i j => by simp only [block_rr]; exact hB i j)

theorem block_isUnitDiag {A : Mat m} {B : Mat n} (hA : IsUnitDiag A) (hB : IsUnitDiag B)
    (X : Rect m n) : IsUnitDiag (block A X B) := fun i =>
  Fin.addCases (motive := fun i => block A X B i i = 1)
    (fun i => by simp only [block_ll]; exact hA i) (fun i => by simp only [block_rr]; exact hB i) i

/-- With both diagonal blocks observed, completing the matrix means choosing the hidden cells of
the off-diagonal block. -/
theorem completable_block_iff {W : RectMask m n} {A : Mat m} {B : Mat n} (hA : IsUnitDiag A)
    (hB : IsUnitDiag B) {M : Rect m n} :
    Completable (blockMask W) (block A M B) ↔ ∃ X, Agrees W M X ∧ IsPsd (block A X B) := by
  constructor
  · intro ⟨Y, hY⟩
    refine ⟨cross Y, fun i j h => ?_, ?_⟩
    · have := hY.agrees (Fin.castAdd n i) (Fin.natAdd m j) (by simpa using h)
      simpa [cross] using this
    · have : block A (cross Y) B = Y := funext fun i => funext fun j =>
        forall_block (P := fun i j => block A (cross Y) B i j = Y i j)
          (fun i j => by
            have := hY.agrees (Fin.castAdd n i) (Fin.castAdd n j) (by simp)
            simp only [block_ll] at *; exact this.symm)
          (fun i j => by simp [cross])
          (fun i j => by simp only [block_rl, cross]; exact hY.psd.1 _ _)
          (fun i j => by
            have := hY.agrees (Fin.natAdd m i) (Fin.natAdd m j) (by simp)
            simp only [block_rr] at *; exact this.symm) i j
      rw [this]; exact hY.psd
  · intro ⟨X, h1, h2⟩
    exact ⟨block A X B, h2, block_isUnitDiag hA hB X,
      forall_block (fun i j _ => by simp) (fun i j h => by simpa using h1 i j (by simpa using h))
        (fun i j h => by simpa using h1 j i (by simpa using h)) (fun i j _ => by simp)⟩

theorem supported_block {W : RectMask m n} {Z : Mat (m + n)} (hZ : IsSym Z)
    (h : Supported W (cross Z)) : Supported (blockMask W) Z :=
  forall_block (fun i j h1 => by simp at h1) (fun i j h1 => h i j (by simpa using h1))
    (fun i j h1 => by rw [hZ]; exact h j i (by simpa using h1)) (fun i j h1 => by simp at h1)

end PsdCorrCompletion
