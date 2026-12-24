/-
The exact growth exponent of rank-one completion is 1, 2 or infinite.

`Growth E a b r s` says that the excess cost dominates the distance to the power `r / s` on the
unit ball. For a mask that carries a table with the given positive margins:
* one active block (strongly connected residual graph): exponent 1,
* connected mask with at least two active blocks: exponent 2,
* disconnected mask: no exponent works.
-/
import QuotientDichotomy.PathBound

namespace QuotientDichotomy
open Lean.Grind

/-- Some path leads from `x` to `y`. -/
def Reach {V : Type} (R : V → V → Prop) (x y : V) : Prop := ∃ n, Path R n x y

/-- Every vertex reaches every vertex. -/
def AllReach {V : Type} (R : V → V → Prop) : Prop := ∀ x y, Reach R x y

theorem fin_uniform {n : Nat} {T : Fin n → Nat → Prop} (h : ∀ i, ∃ k, T i k) :
    ∃ D, ∀ i, ∃ k, k ≤ D ∧ T i k := by
  induction n with
  | zero => exact ⟨0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨D, hD⟩ := ih fun i => h i.castSucc
    obtain ⟨k, hk⟩ := h (Fin.last n)
    refine ⟨max D k, fun i => ?_⟩
    refine Fin.lastCases ⟨k, by omega, hk⟩ (fun j => ?_) i
    obtain ⟨l, h1, h2⟩ := hD j
    exact ⟨l, by omega, h2⟩

theorem vtx_uniform {p q : Nat} {T : Vtx p q → Nat → Prop} (h : ∀ x, ∃ k, T x k) :
    ∃ D, ∀ x, ∃ k, k ≤ D ∧ T x k := by
  obtain ⟨D1, h1⟩ := fin_uniform fun i : Fin p => h (.inl i)
  obtain ⟨D2, h2⟩ := fin_uniform fun j : Fin q => h (.inr j)
  refine ⟨max D1 D2, fun x => ?_⟩
  cases x with
  | inl i => obtain ⟨k, a, b⟩ := h1 i; exact ⟨k, by omega, b⟩
  | inr j => obtain ⟨k, a, b⟩ := h2 j; exact ⟨k, by omega, b⟩

/-- On a finite vertex set, full reachability has a uniform length bound. -/
theorem AllReach.uniform {p q : Nat} {R : Vtx p q → Vtx p q → Prop} (h : AllReach R) :
    ∃ D, ∀ x y, ∃ n, n ≤ D ∧ Path R n x y := by
  obtain ⟨D, hD⟩ := vtx_uniform (T := fun x D => ∀ y, ∃ n, n ≤ D ∧ Path R n x y)
    fun x => vtx_uniform (h x)
  refine ⟨D, fun x y => ?_⟩
  obtain ⟨k, h1, h2⟩ := hD x
  obtain ⟨n, h3, h4⟩ := h2 y
  exact ⟨n, by omega, h4⟩

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]
variable {p q : Nat} {E : Fin p → Fin q → Prop} {F : Fin p → Fin q → K}
  {a : Fin p → K} {b : Fin q → K}

/-- Growth of order `r / s`: for some `c > 0`, `c ‖X - M‖^(2r) ≤ η^(2s)` for every competitor of
every width with `‖X - M‖ ≤ 1`. -/
def Growth (E : Fin p → Fin q → Prop) (a : Fin p → K) (b : Fin q → K) (r s : Nat) : Prop :=
  ∃ c : K, 0 < c ∧ ∀ (d : Nat) (P : Fin p → Fin d → K) (Q : Fin q → Fin d → K),
    Fits E P Q → err a b P Q ≤ 1 → c * err a b P Q ^ r ≤ (gap a b P Q * gap a b P Q) ^ s

theorem res_adj (T : Transport E F a b) : ∀ x y, Res E F x y → Adj E x y
  | .inl _, .inr _, h => h
  | .inr j, .inl i, h => T.supp i j h
  | .inl _, .inl _, h => h
  | .inr _, .inr _, h => h

/-- A strongly connected residual graph forces a connected mask. -/
theorem AllReach.mask (T : Transport E F a b) (h : AllReach (Res E F)) : AllReach (Adj E) :=
  fun x y => let ⟨n, hp⟩ := h x y; ⟨n, hp.mono (res_adj T)⟩

theorem Transport.row_cell (T : Transport E F a b) (i : Fin p) : ∃ j, 0 < F i j := by
  apply Classical.byContradiction
  intro h
  have h0 := T.row i
  rw [fsum_congr fun j => T.zero_of_not (fun h' => h ⟨j, h'⟩), fsum_zero] at h0
  have := T.row_pos i; grind

theorem Transport.col_cell (T : Transport E F a b) (j : Fin q) : ∃ i, 0 < F i j := by
  apply Classical.byContradiction
  intro h
  have h0 := T.col j
  rw [fsum_congr fun i => T.zero_of_not (fun h' => h ⟨i, h'⟩), fsum_zero] at h0
  have := T.col_pos j; grind

/-! ### Tight cuts -/

/-- Total weight of a set of indices. -/
def mass {n : Nat} (w : Fin n → K) (S : Fin n → Bool) : K := fsum fun i => if S i then w i else 0

/-- A proper nonempty row set `I` whose observed cells all lie in the column set `J`, with equal
total margins. -/
structure TightCut (E : Fin p → Fin q → Prop) (a : Fin p → K) (b : Fin q → K)
    (I : Fin p → Bool) (J : Fin q → Bool) : Prop where
  nonempty : ∃ i, I i = true
  proper : ∃ i, I i = false
  closed : ∀ i j, E i j → I i = true → J j = true
  tight : mass a I = mass b J

theorem mass_compl {n : Nat} (w : Fin n → K) (S : Fin n → Bool) :
    (fsum fun i => if S i then 0 else w i) = fsum w - mass w S := by
  unfold mass; rw [← fsum_sub]
  exact fsum_congr fun i => by cases S i <;> simp <;> grind

theorem mass_pos {n : Nat} {w : Fin n → K} {S : Fin n → Bool} (hw : ∀ i, 0 < w i)
    (h : ∃ i, S i = true) : 0 < mass w S := by
  obtain ⟨i, hi⟩ := h
  have h1 := le_fsum (f := fun i => if S i then w i else 0) (fun i => by
    split
    · exact Std.le_of_lt (hw i)
    · grind) i
  simp only [hi, ite_true] at h1
  have := hw i
  unfold mass; grind

theorem mass_lt {n : Nat} {w : Fin n → K} {S : Fin n → Bool} (hw : ∀ i, 0 < w i)
    (h : ∃ i, S i = false) : mass w S < fsum w := by
  have h1 := mass_pos (S := fun i => !S i) hw (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩)
  have h2 := mass_compl w S
  have h3 : mass w (fun i => !S i) = fsum fun i => if S i then 0 else w i :=
    fsum_congr fun i => by cases h : S i <;> simp [h]
  grind

/-- Weight of a closed column set minus weight of its rows is the table weight entering the
columns from outside rows. -/
theorem cut_balance (T : Transport E F a b) {I : Fin p → Bool} {J : Fin q → Bool}
    (hc : ∀ i j, E i j → I i = true → J j = true) :
    mass b J - mass a I =
      fsum fun i => fsum fun j => if !I i && J j then F i j else 0 := by
  have h1 : mass a I = fsum fun i => fsum fun j => if I i then F i j else 0 := by
    refine fsum_congr fun i => ?_
    cases hi : I i
    · simp [fsum_zero]
    · simp [T.row]
  have h2 : mass b J = fsum fun i => fsum fun j => if J j then F i j else 0 := by
    rw [fsum_comm]
    refine fsum_congr fun j => ?_
    cases hj : J j
    · simp [fsum_zero]
    · simp [T.col]
  rw [h1, h2, ← fsum_sub]
  refine fsum_congr fun i => ?_
  rw [← fsum_sub]
  refine fsum_congr fun j => ?_
  cases hi : I i <;> cases hj : J j <;> simp
  · grind
  · grind
  · have : F i j = 0 := T.zero_of_not fun h => by
      have := hc i j (T.supp i j h) hi; rw [hj] at this; cases this
    rw [this]; grind
  · grind

/-- **Blocks and cuts.** The residual graph is strongly connected (one active block) exactly when
the mask has no proper tight cut. In particular this does not depend on the chosen table. -/
theorem strong_iff_no_tight_cut (T : Transport E F a b) :
    AllReach (Res E F) ↔ ¬ ∃ I J, TightCut E a b I J := by
  constructor
  · rintro hs ⟨I, J, hne, hpr, hcl, htight⟩
    have hb := cut_balance T hcl
    have hnn : ∀ i j, 0 ≤ (if !I i && J j then F i j else 0) := by
      intro i j; split
      · exact T.nonneg i j
      · grind
    have hz : ∀ i j, J j = true → 0 < F i j → I i = true := by
      intro i j hj hF
      have h0 := fsum_eq_zero (fun i => fsum_nn (hnn i)) (by grind) i
      have h1 := fsum_eq_zero (hnn i) (by grind) j
      cases hi : I i
      · simp [hi, hj] at h1; grind
      · rfl
    obtain ⟨i, hi⟩ := hne
    obtain ⟨i', hi'⟩ := hpr
    obtain ⟨n, hp⟩ := hs (.inl i) (.inl i')
    have := hp.closed (S := fun x => match x with
      | .inl i => I i = true
      | .inr j => J j = true) (by
        intro x y r hx
        match x, y, r with
        | .inl i, .inr j, r => exact hcl i j r hx
        | .inr j, .inl i, r => exact hz i j hx r) hi
    simp only [hi'] at this; cases this
  · intro hno x y
    apply Classical.byContradiction
    intro hxy
    apply hno
    classical
    refine ⟨fun i => decide (Reach (Res E F) x (.inl i)),
      fun j => decide (Reach (Res E F) x (.inr j)), ?_, ?_, ?_, ?_⟩
    · cases x with
      | inl i => exact ⟨i, by simpa using ⟨0, .nil _⟩⟩
      | inr j =>
        obtain ⟨i, hi⟩ := T.col_cell j
        exact ⟨i, by simpa using ⟨1, .snoc (.nil _) hi⟩⟩
    · cases y with
      | inl i => exact ⟨i, by simpa using hxy⟩
      | inr j =>
        obtain ⟨i, hi⟩ := T.col_cell j
        refine ⟨i, ?_⟩
        simp only [decide_eq_false_iff_not]
        rintro ⟨n, hp⟩
        exact hxy ⟨n + 1, .snoc hp (T.supp i j hi)⟩
    · intro i j hE hi
      simp only [decide_eq_true_eq] at hi ⊢
      obtain ⟨n, hp⟩ := hi
      exact ⟨n + 1, .snoc hp hE⟩
    · have hb := cut_balance T (I := fun i => decide (Reach (Res E F) x (.inl i)))
        (J := fun j => decide (Reach (Res E F) x (.inr j))) (by
          intro i j hE hi
          simp only [decide_eq_true_eq] at hi ⊢
          obtain ⟨n, hp⟩ := hi
          exact ⟨n + 1, .snoc hp hE⟩)
      have hz : (fsum fun i => fsum fun j =>
          if !decide (Reach (Res E F) x (.inl i)) && decide (Reach (Res E F) x (.inr j))
            then F i j else 0) = 0 := by
        rw [fsum_congr fun i => fsum_congr fun j =>
          show (if !decide (Reach (Res E F) x (.inl i)) && decide (Reach (Res E F) x (.inr j))
            then F i j else 0) = 0 from ?_, fsum_congr fun i => fsum_zero q, fsum_zero]
        split
        · rename_i h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq] at h
          obtain ⟨h1, n, hp⟩ := h
          exact T.zero_of_not fun hF => h1 ⟨n + 1, .snoc hp hF⟩
        · rfl
      rw [hz] at hb; grind

/-! ### Explicit families in two dimensions -/

/-- The plane vector `(x, y)`. -/
def pair (x y : K) : Fin 2 → K := fun k => if k = 0 then x else y

theorem dot_pair (x y x' y' : K) : dot (pair x y) (pair x' y') = x * x' + y * y' := by
  have h0 : (Fin.castSucc (Fin.last 0) : Fin 2) = 0 := rfl
  have h1 : (Fin.last 1 : Fin 2) ≠ 0 := by decide
  simp only [dot, fsum, pair, h0, h1, ite_true, ite_false]
  grind

theorem fsum_prod {m n : Nat} (f : Fin m → K) (g : Fin n → K) :
    (fsum fun i => fsum fun j => f i * g j) = fsum f * fsum g := by
  rw [fsum_congr fun i => fsum_mul (f i) g, fsum_congr fun i => show
    f i * fsum g = fsum g * f i by grind, fsum_mul]
  grind

/-- Rows of the tight ray. -/
def rayP (I : Fin p → Bool) (t : K) (i : Fin p) : Fin 2 → K := if I i then pair 1 0 else pair 1 t

/-- Columns of the tight ray. -/
def rayQ (J : Fin q → Bool) (t : K) (j : Fin q) : Fin 2 → K :=
  if J j then pair 1 0 else pair (1 - t * t) t

/-- Entrywise the ray is the target minus `t²` times the block `I × Jᶜ`. -/
theorem ray_entry (I : Fin p → Bool) (J : Fin q → Bool) (t : K) (i : Fin p) (j : Fin q) :
    dot (rayP I t i) (rayQ J t j) = 1 - (if I i && !J j then t * t else 0) := by
  unfold rayP rayQ
  cases I i <;> cases J j <;> simp [dot_pair] <;> grind

/-- **Tight ray.** Lowering the unobserved block `I × Jᶜ` of a tight cut by `ε = t²` keeps all
observations, moves the matrix by `ε √(α(1-α))` and costs only `(1-α) ε² / 2`. -/
theorem tight_ray (T : Transport E F a b) {I : Fin p → Bool} {J : Fin q → Bool}
    (hc : TightCut E a b I J) (t : K) :
    Fits E (rayP I t) (rayQ J t) ∧
    err a b (rayP I t) (rayQ J t) = mass a I * (1 - mass a I) * t ^ 4 ∧
    gap a b (rayP I t) (rayQ J t) = (1 - mass a I) / 2 * t ^ 4 := by
  have e4 : t ^ 4 = t * t * (t * t) := by grind
  refine ⟨?_, ?_, ?_⟩
  · intro i j hE
    rw [ray_entry]
    cases hi : I i
    · simp; grind
    · have := hc.closed i j hE hi
      simp [this]; grind
  · unfold err
    rw [fsum_congr fun i => fsum_congr fun j => show _ =
      (if I i then a i else 0) * ((t * t * (t * t)) * (if J j then 0 else b j)) by
        rw [ray_entry]; cases I i <;> cases J j <;> simp <;> grind]
    rw [fsum_prod, fsum_mul, mass_compl, T.total_col, ← hc.tight, e4]
    show mass a I * _ = _
    grind
  · unfold gap
    have h1 : (fsum fun i => a i * nsq (rayP I t i)) = 1 + t * t * (1 - mass a I) := by
      rw [fsum_congr fun i => show _ = a i + t * t * (if I i then 0 else a i) by
        unfold rayP nsq; cases I i <;> simp [dot_pair] <;> grind]
      rw [fsum_add, fsum_mul, mass_compl, T.total]
    have h2 : (fsum fun j => b j * nsq (rayQ J t j))
        = 1 + (t * t * (t * t) - t * t) * (1 - mass a I) := by
      rw [fsum_congr fun j => show _ = b j + (t * t * (t * t) - t * t) * (if J j then 0 else b j) by
        unfold rayQ nsq; cases J j <;> simp [dot_pair] <;> grind]
      rw [fsum_add, fsum_mul, mass_compl, T.total_col, hc.tight]
    rw [h1, h2, e4]; grind

/-- The squared trace norm along the ray for every real step. In orthonormal cut coordinates the
moving part is `[[α, s-ε], [s, 1-α]]` with `s² = α(1-α)`. For a 2 by 2 matrix with determinant of
known sign, the squared trace norm is the squared Frobenius norm plus twice the absolute
determinant; the determinant here is `s ε`, and the sum is exactly `1 + ε²` for `s ε ≥ 0`. -/
theorem ray_trace_identity {α s ε : K} (hs : s * s = α * (1 - α)) :
    α * (1 - α) - s * (s - ε) = s * ε ∧
    α * α + (1 - α) * (1 - α) + s * s + (s - ε) * (s - ε) + 2 * (s * ε) = 1 + ε * ε := by
  constructor <;> grind

theorem fsum_pick {n : Nat} (w : Fin n → K) (k : Fin n) :
    (fsum fun i => if i = k then w i else 0) = w k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    simp only [fsum]
    refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [fsum_congr fun i : Fin n => ite_eq_right (show ¬ i.castSucc = Fin.last n by
        intro h; have := congrArg Fin.val h; simp at this; omega), fsum_zero]
      simp; grind
    · have hne : ¬ Fin.last n = l.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [ite_eq_right hne, fsum_congr fun i : Fin n => show
        (if i.castSucc = l.castSucc then w i.castSucc else 0)
          = (if i = l then (fun i : Fin n => w i.castSucc) i else 0) by
            simp only [Fin.castSucc_inj], ih]
      grind

/-- Raising one unobserved entry by `t²` costs `(a i + b j) t² / 2`: exponent 1 is attained. -/
theorem single_cell_family (T : Transport E F a b) {i₀ : Fin p} {j₀ : Fin q} (h0 : ¬ E i₀ j₀)
    (t : K) : ∃ (P : Fin p → Fin 2 → K) (Q : Fin q → Fin 2 → K), Fits E P Q ∧
      err a b P Q = a i₀ * b j₀ * t ^ 4 ∧ gap a b P Q = (a i₀ + b j₀) / 2 * t ^ 2 := by
  have e4 : t ^ 4 = t * t * (t * t) := by grind
  have hdot : ∀ i j, dot (if i = i₀ then pair 1 t else pair 1 0 : Fin 2 → K)
      (if j = j₀ then pair 1 t else pair 1 0) = 1 + if i = i₀ ∧ j = j₀ then t * t else 0 := by
    intro i j
    by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj, dot_pair] <;> grind
  refine ⟨fun i => if i = i₀ then pair 1 t else pair 1 0,
    fun j => if j = j₀ then pair 1 t else pair 1 0, ?_, ?_, ?_⟩
  · intro i j hE
    rw [hdot, ite_eq_right]
    · grind
    · rintro ⟨rfl, rfl⟩; exact h0 hE
  · unfold err
    rw [fsum_congr fun i => fsum_congr fun j => show _ =
      (if i = i₀ then a i else 0) * (t * t * (t * t) * (if j = j₀ then b j else 0)) by
        rw [hdot]; by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj] <;> grind]
    rw [fsum_prod, fsum_mul, fsum_pick, fsum_pick, e4]; grind
  · unfold gap
    have hn : ∀ {n : Nat} (w : Fin n → K) (k : Fin n), fsum w = 1 →
        (fsum fun i => w i * nsq (if i = k then pair 1 t else pair 1 0 : Fin 2 → K))
          = 1 + t * t * w k := by
      intro n w k hw
      rw [fsum_congr fun i => show _ = w i + t * t * (if i = k then w i else 0) by
        unfold nsq; by_cases hi : i = k <;> simp [hi, dot_pair] <;> grind]
      rw [fsum_add, fsum_mul, fsum_pick, hw]
    rw [hn a i₀ T.total, hn b j₀ T.total_col]
    grind

/-- **Flat family.** On a disconnected mask some competitor agrees on every observed cell, costs
exactly as much as the target, and is a different matrix. -/
theorem flat_family (T : Transport E F a b) (hdis : ¬ AllReach (Adj E)) :
    ∃ (P : Fin p → Fin 2 → K) (Q : Fin q → Fin 2 → K), Fits E P Q ∧
      gap a b P Q = 0 ∧ 0 < err a b P Q ∧ err a b P Q ≤ 1 := by
  classical
  have ⟨x, y, hxy⟩ : ∃ x y, ¬ Reach (Adj E) x y := by
    simpa [AllReach, Classical.not_forall] using hdis
  have step : ∀ {u v}, Adj E u v → Reach (Adj E) x u → Reach (Adj E) x v :=
    fun r ⟨n, hp⟩ => ⟨n + 1, .snoc hp r⟩
  obtain ⟨i, hi⟩ : ∃ i, Reach (Adj E) x (.inl i) := by
    cases x with
    | inl i => exact ⟨i, 0, .nil _⟩
    | inr j =>
      obtain ⟨i, hi⟩ := T.col_cell j
      exact ⟨i, 1, .snoc (.nil _) (T.supp i j hi)⟩
  obtain ⟨j, hj⟩ : ∃ j, ¬ Reach (Adj E) x (.inr j) := by
    cases y with
    | inr j => exact ⟨j, hxy⟩
    | inl i =>
      obtain ⟨j, hj⟩ := T.row_cell i
      exact ⟨j, fun h => hxy (step (u := .inr j) (v := .inl i) (T.supp i j hj) h)⟩
  -- the unit vector `(3/5, 4/5)` replaces `(1, 0)` outside the component of `x`
  have h25 : (0 : K) < 5 := by grind [one_pos (K := K)]
  let w (z : Vtx p q) : Fin 2 → K :=
    if Reach (Adj E) x z then pair 1 0 else pair (3 / 5) (4 / 5)
  have hnsq : ∀ z, nsq (w z) = 1 := by
    intro z; simp only [w]; unfold nsq; split <;> rw [dot_pair] <;> grind
  have hf : Fits E (fun i => w (.inl i)) (fun j => w (.inr j)) := by
    intro i j hE
    have : Reach (Adj E) x (.inl i) ↔ Reach (Adj E) x (.inr j) :=
      ⟨step (u := .inl i) (v := .inr j) hE, step (u := .inr j) (v := .inl i) hE⟩
    have e : w (.inl i) = w (.inr j) := by simp only [w, this]
    show dot (w (.inl i)) (w (.inr j)) = 1
    rw [e]; exact hnsq _
  have hcell : ∀ i j, 0 ≤ a i * b j * ((dot (w (.inl i)) (w (.inr j)) - 1) *
      (dot (w (.inl i)) (w (.inr j)) - 1)) := fun i j => mul_nn
    (mul_nn (Std.le_of_lt (T.row_pos i)) (Std.le_of_lt (T.col_pos j))) (sq_nn _)
  refine ⟨_, _, hf, ?_, ?_, ?_⟩
  · unfold gap
    rw [fsum_congr fun i => show a i * nsq (w (.inl i)) = a i by rw [hnsq]; grind,
      fsum_congr fun j => show b j * nsq (w (.inr j)) = b j by rw [hnsq]; grind,
      T.total, T.total_col]
    grind
  · have h1 := Std.le_trans (le_fsum (hcell i) j)
      (le_fsum (fun i => fsum_nn (hcell i)) i)
    have h2 : dot (w (.inl i)) (w (.inr j)) = 3 / 5 := by
      simp only [w, ite_eq_left hi, ite_eq_right hj]; rw [dot_pair]; grind
    rw [h2] at h1
    have h3 := mul_pos' (T.row_pos i) (T.col_pos j)
    unfold err
    grind
  · refine err_le_of_pointwise T fun i j => ?_
    simp only [w]
    split <;> split <;> rw [dot_pair] <;> grind

/-! ### Exponents -/

/-- A family with error `M t^m` and excess cost `N t^n` rules out every growth order below
`2 n / m`. -/
theorem Growth.exponent_le {r s m n : Nat} (h : Growth E a b r s) {M N : K} (hM : 0 < M)
    (hM1 : M ≤ 1)
    (fam : ∀ t : K, 0 < t → t ≤ 1 → ∃ (P : Fin p → Fin 2 → K) (Q : Fin q → Fin 2 → K),
      Fits E P Q ∧ err a b P Q = M * t ^ m ∧ gap a b P Q = N * t ^ n) :
    n * (2 * s) ≤ m * r := by
  apply Classical.byContradiction
  intro hlt
  obtain ⟨c, hc, h⟩ := h
  refine no_power_bound (r := m * r) (s := n * (2 * s)) (mul_pos' hc (pow_pos' hM r))
    (pow_nn (sq_nn N) s) (by omega) fun t ht ht1 => ?_
  obtain ⟨P, Q, h1, h2, h3⟩ := fam t ht ht1
  have hp1 := pow_anti (Std.le_of_lt ht) ht1 (Nat.zero_le m)
  rw [pow_zero'] at hp1
  have h4 := h 2 P Q h1 (by
    rw [h2]
    have h5 := mul_le_mul_l (Std.le_of_lt hM) hp1
    grind)
  have e : N * t ^ n * (N * t ^ n) = (N * N) * t ^ (n * 2) := by
    rw [pow_mul' t n 2]; grind
  rw [h2, h3, e, mul_pow', mul_pow', ← pow_mul', ← pow_mul', Nat.mul_assoc] at h4
  grind

/-- **One active block: exponent 1.** Growth holds for every order `r / s ≥ 1`. -/
theorem growth_one_block (T : Transport E F a b) (hs : AllReach (Res E F)) {r s : Nat}
    (hrs : s ≤ r) : Growth E a b r s := by
  obtain ⟨D, hD⟩ := hs.uniform
  obtain ⟨φ, hφ, hF⟩ : ∃ φ : K, 0 < φ ∧ ∀ i j, 0 < F i j → φ ≤ F i j := by
    have h : ∀ i, ∃ m : K, 0 < m ∧ ∀ j, 0 < F i j → m ≤ F i j := fun i => exists_pos_lower (F i)
    obtain ⟨m, hm, h2⟩ := exists_pos_lower fun i => Classical.choose (h i)
    refine ⟨m, hm, fun i j hij => ?_⟩
    have h3 := Classical.choose_spec (h i)
    exact Std.le_trans (h2 i h3.1) (h3.2 j hij)
  have hA := sq_nn ((D : K) * (1 + (D : K) * D) / φ)
  generalize hAe : (D : K) * (1 + (D : K) * D) / φ * ((D : K) * (1 + (D : K) * D) / φ) = A at hA
  have hA1 : 0 < A + 1 := by grind [one_pos (K := K)]
  refine ⟨((A + 1) ^ s)⁻¹, inv_pos' (pow_pos' hA1 s), fun d P Q hf h1 => ?_⟩
  have h2 := linear_bound T hf hφ hF hD
  rw [hAe] at h2
  have h0 := err_nn T (P := P) (Q := Q)
  have h3 : err a b P Q ≤ (A + 1) * (gap a b P Q * gap a b P Q) := by
    have := sq_nn (gap a b P Q); grind
  have h4 := pow_mono h0 h3 s
  rw [mul_pow'] at h4
  have h5 := pow_anti h0 h1 hrs
  have hp := pow_pos' hA1 s
  have hi : (A + 1) ^ s * ((A + 1) ^ s)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  generalize (A + 1) ^ s = X at h4 hp hi ⊢
  generalize err a b P Q ^ r = x at h5 ⊢
  apply le_of_mul_le hp
  have e : X * (X⁻¹ * x) = x := by grind
  rw [e]
  exact Std.le_trans h5 h4

/-- With one active block and at least one unobserved cell the orders are exactly `r / s ≥ 1`. -/
theorem growth_one_block_iff (T : Transport E F a b) (hs : AllReach (Res E F))
    (hcell : ∃ i j, ¬ E i j) (r s : Nat) : Growth E a b r s ↔ s ≤ r := by
  refine ⟨fun h => ?_, growth_one_block T hs⟩
  obtain ⟨i, j, h0⟩ := hcell
  have ha := le_fsum (fun i => Std.le_of_lt (T.row_pos i)) i
  have hb := le_fsum (fun j => Std.le_of_lt (T.col_pos j)) j
  rw [T.total] at ha
  rw [T.total_col] at hb
  have h1 := mul_le_mul_l (Std.le_of_lt (T.row_pos i)) hb
  have := h.exponent_le (m := 4) (n := 2) (mul_pos' (T.row_pos i) (T.col_pos j)) (by grind)
    fun t _ _ => single_cell_family T h0 t
  omega

/-- Connected masks have quadratic growth. -/
theorem growth_connected (T : Transport E F a b) (hc : AllReach (Adj E)) {r s : Nat}
    (hrs : 2 * s ≤ r) : Growth E a b r s := by
  obtain ⟨D, hD⟩ := hc.uniform
  obtain ⟨m1, k1, l1⟩ := exists_pos_lower a
  obtain ⟨m2, k2, l2⟩ := exists_pos_lower b
  obtain ⟨μ, hμ, ha, hb⟩ : ∃ μ : K, 0 < μ ∧ (∀ i, μ ≤ a i) ∧ ∀ j, μ ≤ b j := by
    rcases Std.le_total (a := m1) (b := m2) with h | h
    · exact ⟨m1, k1, fun i => l1 i (T.row_pos i), fun j => Std.le_trans h (l2 j (T.col_pos j))⟩
    · exact ⟨m2, k2, fun i => Std.le_trans h (l1 i (T.row_pos i)), fun j => l2 j (T.col_pos j)⟩
  have hA : 0 < 8 * ((1 + (D : K) * D) * (1 + (D : K) * D)) := by
    have h0 := sq_nn (D : K)
    have := mul_nn h0 h0
    grind [one_pos (K := K)]
  have hq : ∀ (d : Nat) (P : Fin p → Fin d → K) (Q : Fin q → Fin d → K), Fits E P Q →
      err a b P Q ≤ 1 →
      μ * err a b P Q ≤ 8 * ((1 + (D : K) * D) * (1 + (D : K) * D)) * gap a b P Q :=
    fun d P Q hf h1 => quadratic_growth T hf hμ ha hb (fun i j => hD _ _) h1
  generalize 8 * ((1 + (D : K) * D) * (1 + (D : K) * D)) = A at hA hq
  have hAA := mul_pos' hA hA
  have hμμ := mul_pos' hμ hμ
  refine ⟨(μ * μ) ^ s * ((A * A) ^ s)⁻¹, mul_pos' (pow_pos' hμμ s) (inv_pos' (pow_pos' hAA s)),
    fun d P Q hf h1 => ?_⟩
  have h0 := err_nn T (P := P) (Q := Q)
  have h2 := hq d P Q hf h1
  have h3 := sq_le_of_abs h2 (by
    have := mul_nn (Std.le_of_lt hμ) h0
    have := mul_nn (Std.le_of_lt hA) (gap_nn T hf)
    grind)
  have h4 := pow_mono (mul_nn (Std.le_of_lt hμμ) (sq_nn (err a b P Q))) (show
    μ * μ * (err a b P Q * err a b P Q) ≤ A * A * (gap a b P Q * gap a b P Q) by grind) s
  rw [mul_pow', mul_pow' (A * A)] at h4
  have e : (err a b P Q * err a b P Q) ^ s = err a b P Q ^ (2 * s) := by
    rw [pow_mul']; congr 1; grind
  rw [e] at h4
  have h5 := mul_le_mul_l (pow_nn (Std.le_of_lt hμμ) s) (pow_anti h0 h1 hrs)
  have hp := pow_pos' hAA s
  have hi : (A * A) ^ s * ((A * A) ^ s)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  generalize (A * A) ^ s = X at h4 hp hi ⊢
  generalize (μ * μ) ^ s = Y at h4 h5 ⊢
  generalize err a b P Q ^ r = x at h5 ⊢
  apply le_of_mul_le hp
  have e : X * (Y * X⁻¹ * x) = Y * x := by grind
  rw [e]
  exact Std.le_trans h5 h4

/-- **At least two active blocks, connected mask: exponent 2.** Growth of order `r / s` holds
exactly when `r / s ≥ 2`. -/
theorem growth_tight_iff (T : Transport E F a b) (hc : AllReach (Adj E))
    (hs : ¬ AllReach (Res E F)) (r s : Nat) : Growth E a b r s ↔ 2 * s ≤ r := by
  refine ⟨fun h => ?_, growth_connected T hc⟩
  obtain ⟨I, J, hcut⟩ : ∃ I J, TightCut E a b I J :=
    Classical.byContradiction fun h' => hs ((strong_iff_no_tight_cut T).mpr h')
  have h1 := mass_pos T.row_pos hcut.nonempty
  have h2 := mass_lt T.row_pos hcut.proper
  rw [T.total] at h2
  have h3 := mul_pos' h1 (show 0 < 1 - mass a I by grind)
  have h4 := sq_nn (mass a I)
  have := h.exponent_le (m := 4) (n := 4) h3 (by grind)
    fun t _ _ => ⟨_, _, tight_ray T hcut t⟩
  omega

/-- **Disconnected mask: no exponent.** -/
theorem no_growth_disconnected (T : Transport E F a b) (hdis : ¬ AllReach (Adj E)) {r s : Nat}
    (hs : 0 < s) : ¬ Growth E a b r s := by
  rintro ⟨c, hc, h⟩
  obtain ⟨P, Q, h1, h2, h3, h4⟩ := flat_family T hdis
  have h5 := h 2 P Q h1 h4
  have h6 := mul_pos' hc (pow_pos' h3 r)
  obtain ⟨s, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [h2, pow_succ'] at h5
  grind

/-- **Trichotomy.** Every mask carrying a table with positive margins falls into exactly one of
three cases, with growth exponent 1, 2 or none. -/
theorem growth_trichotomy (T : Transport E F a b) :
    (AllReach (Res E F) ∧ AllReach (Adj E) ∧ (∀ r s, s ≤ r → Growth E a b r s) ∧
      ((∃ i j, ¬ E i j) → ∀ r s, Growth E a b r s ↔ s ≤ r)) ∨
    (¬ AllReach (Res E F) ∧ AllReach (Adj E) ∧ ∀ r s, Growth E a b r s ↔ 2 * s ≤ r) ∨
    (¬ AllReach (Res E F) ∧ ¬ AllReach (Adj E) ∧ ∀ r s, 0 < s → ¬ Growth E a b r s) := by
  by_cases h1 : AllReach (Res E F)
  · exact .inl ⟨h1, h1.mask T, fun r s h => growth_one_block T h1 h,
      fun h r s => growth_one_block_iff T h1 h r s⟩
  · by_cases h2 : AllReach (Adj E)
    · exact .inr (.inl ⟨h1, h2, growth_tight_iff T h2 h1⟩)
    · exact .inr (.inr ⟨h1, h2, fun r s hs => no_growth_disconnected T h2 hs⟩)

end
end QuotientDichotomy
