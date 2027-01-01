import HallGrassmannian.TightCutLattice

/-!
# Components of a routing and strict certificates

Given a routing `Z`, walk from a row to a column along any observed cell, and from a column to a row
along a cell that carries flow. Two vertices are in the same class if each can be reached from the
other. The rows and columns reachable from a vertex form a tight cut, and so contractive
certificates are pinned on every single class. A routing can be chosen to be positive on every
observed cell inside a class. For such a routing the loss of length controls all differences inside
a class. This gives certificates with room to spare, in particular strict ones under strict Hall.
-/

namespace HallGrassmannian

section
variable {k m n : Nat}

/-- Walks: rows to columns along observed cells, columns to rows along cells with flow. -/
inductive Reach (Ω : Mask m n) (Z : Mat m n) (p : Fin m ⊕ Fin n) : Fin m ⊕ Fin n → Prop
  | refl : Reach Ω Z p p
  | fwd {i j} : Reach Ω Z p (.inl i) → Ω i j = true → Reach Ω Z p (.inr j)
  | back {i j} : Reach Ω Z p (.inr j) → 0 < Z i j → Reach Ω Z p (.inl i)

theorem Reach.trans {Ω : Mask m n} {Z : Mat m n} {p q r : Fin m ⊕ Fin n} (h : Reach Ω Z p q)
    (h' : Reach Ω Z q r) : Reach Ω Z p r := by
  induction h' with
  | refl => exact h
  | fwd _ ho ih => exact ih.fwd ho
  | back _ hz ih => exact ih.back hz

/-- Mutual reachability. -/
def Same (Ω : Mask m n) (Z : Mat m n) (p q : Fin m ⊕ Fin n) : Prop :=
  Reach Ω Z p q ∧ Reach Ω Z q p

theorem Same.symm {Ω : Mask m n} {Z : Mat m n} {p q : Fin m ⊕ Fin n} (h : Same Ω Z p q) :
    Same Ω Z q p := ⟨h.2, h.1⟩
theorem Same.trans {Ω : Mask m n} {Z : Mat m n} {p q r : Fin m ⊕ Fin n} (h : Same Ω Z p q)
    (h' : Same Ω Z q r) : Same Ω Z p r := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

open Classical in
/-- Rows whose vertex satisfies `P`. -/
noncomputable def rowSel (P : Fin m ⊕ Fin n → Prop) : Sel m := fun i => decide (P (.inl i))

open Classical in
/-- Columns whose vertex satisfies `P`. -/
noncomputable def colSel (P : Fin m ⊕ Fin n → Prop) : Sel n := fun j => decide (P (.inr j))

theorem rowSel_iff {P : Fin m ⊕ Fin n → Prop} {i : Fin m} : rowSel P i = true ↔ P (.inl i) := by
  simp [rowSel]
theorem colSel_iff {P : Fin m ⊕ Fin n → Prop} {j : Fin n} : colSel P j = true ↔ P (.inr j) := by
  simp [colSel]

theorem routing_obs {Ω : Mask m n} {a : Vec m} {b : Vec n} {Z : Mat m n} (hZ : Routing Ω a b Z)
    {i : Fin m} {j : Fin n} (h : 0 < Z i j) : Ω i j = true := by
  apply Classical.byContradiction
  intro hn; have := hZ.supp i j (by simpa using hn); grind

/-- A vertex set that is closed under walking steps is closed and balanced. -/
theorem stepClosed_balanced {Ω : Mask m n} {a : Vec m} {b : Vec n} {Z : Mat m n}
    (hZ : Routing Ω a b Z) {P : Fin m ⊕ Fin n → Prop}
    (h1 : ∀ i j, P (.inl i) → Ω i j = true → P (.inr j))
    (h2 : ∀ i j, P (.inr j) → 0 < Z i j → P (.inl i)) :
    Closed Ω (rowSel P) (colSel P) ∧ massOn a (rowSel P) = massOn b (colSel P) := by
  refine ⟨fun i j hi ho => colSel_iff.2 (h1 i j (rowSel_iff.1 hi) ho), ?_⟩
  have e1 : massOn a (rowSel P) = ∑ i, ∑ j, (if rowSel P i = true then Z i j else 0) :=
    fsum_congr fun i => by
      simp only [res_apply]; split
      · rw [hZ.row]
      · rw [sum_zero]
  have e2 : massOn b (colSel P) = ∑ j, ∑ i, (if colSel P j = true then Z i j else 0) :=
    fsum_congr fun j => by
      simp only [res_apply]; split
      · rw [hZ.col]
      · rw [sum_zero]
  rw [e1, e2, sum_comm]
  refine fsum_congr fun j => fsum_congr fun i => ?_
  by_cases hz : 0 < Z i j
  · by_cases hP : P (.inl i)
    · simp only [rowSel_iff.2 hP, colSel_iff.2 (h1 i j hP (routing_obs hZ hz)), ite_true]
    · have hP' : ¬ P (.inr j) := fun h => hP (h2 i j h hz)
      simp only [rowSel_iff, colSel_iff, hP, hP', ite_false]
  · have := hZ.nonneg i j
    have : Z i j = 0 := by grind
    rw [this]; simp

theorem res_colSel_sub {P Q : Fin m ⊕ Fin n → Prop} (v : Vec n) :
    res (colSel P) v - res (colSel fun q => P q ∧ ¬ Q q) v = res (colSel fun q => P q ∧ Q q) v := by
  funext j
  simp only [sub_apply, res_apply, colSel]
  by_cases h1 : P (.inr j) <;> by_cases h2 : Q (.inr j) <;> simp [h1, h2] <;> grind

theorem res_rowSel_sub {P Q : Fin m ⊕ Fin n → Prop} (u : Vec m) :
    res (rowSel P) u - res (rowSel fun q => P q ∧ ¬ Q q) u = res (rowSel fun q => P q ∧ Q q) u := by
  funext j
  simp only [sub_apply, res_apply, rowSel]
  by_cases h1 : P (.inl j) <;> by_cases h2 : Q (.inl j) <;> simp [h1, h2] <;> grind

/-- **Certificates are pinned on every class.** -/
theorem class_pinned {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z Y : Mat m n}
    (hZ : Routing Ω (sqv u) (sqv v) Z) (hY : IsCert Ω u v Y) (hb : BoundSq Y 1)
    (p : Fin m ⊕ Fin n) :
    mv Y (res (colSel (Same Ω Z p)) v) = res (rowSel (Same Ω Z p)) u ∧
      mv (tr Y) (res (rowSel (Same Ω Z p)) u) = res (colSel (Same Ω Z p)) v := by
  have A := stepClosed_balanced hZ (P := Reach Ω Z p) (fun _ _ h ho => h.fwd ho)
    (fun _ _ h hz => h.back hz)
  have B := stepClosed_balanced hZ (P := fun q => Reach Ω Z p q ∧ ¬ Reach Ω Z q p)
    (fun i j h ho => ⟨h.1.fwd ho, fun h' => h.2 ((Reach.refl.fwd ho).trans h')⟩)
    (fun i j h hz => ⟨h.1.back hz, fun h' => h.2 ((Reach.refl.back hz).trans h')⟩)
  rw [massOn_sqv, massOn_sqv] at A B
  obtain ⟨a1, a2⟩ := balanced_pinned hY hb A.1 A.2
  obtain ⟨b1, b2⟩ := balanced_pinned hY hb B.1 B.2
  have e1 := res_colSel_sub (P := Reach Ω Z p) (Q := fun q => Reach Ω Z q p) v
  have e2 := res_rowSel_sub (P := Reach Ω Z p) (Q := fun q => Reach Ω Z q p) u
  change _ = res (colSel (Same Ω Z p)) v at e1
  change _ = res (rowSel (Same Ω Z p)) u at e2
  rw [← e1, ← e2, mv_sub, mv_sub, a1, a2, b1, b2]
  exact ⟨rfl, rfl⟩

/-! ### A routing that is positive on all cells inside classes -/

/-- A routing that uses every observed cell inside its classes. -/
structure FullRouting (Ω : Mask m n) (a : Vec m) (b : Vec n) (Z : Mat m n) : Prop
    extends Routing Ω a b Z where
  full : ∀ i j, Ω i j = true → Reach Ω Z (.inr j) (.inl i) → 0 < Z i j

/-- Net outflow of a signed array at a vertex. -/
def netOut (D : Mat m n) : Fin m ⊕ Fin n → Rat
  | .inl i => ∑ j, D i j
  | .inr j => -∑ i, D i j

/-- The array with a single entry `c` in the cell `(i, j)`. -/
def cell (i : Fin m) (j : Fin n) (c : Rat) : Mat m n :=
  fun x y => if x = i then (if y = j then c else 0) else 0

theorem netOut_cell (i : Fin m) (j : Fin n) (c : Rat) (q : Fin m ⊕ Fin n) :
    netOut (cell i j c) q = (if q = .inl i then c else 0) - if q = .inr j then c else 0 := by
  match q with
  | .inl x =>
    simp only [netOut, cell]
    by_cases hx : x = i
    · simp only [hx, ite_true]; rw [fsum_single j fun _ => c]; simp; grind
    · simp only [hx, ite_false]; rw [sum_zero]; simp [hx]; grind
  | .inr y =>
    simp only [netOut, cell]
    rw [fsum_single i fun _ => if y = j then c else 0]
    by_cases hy : y = j <;> simp [hy] <;> grind

theorem netOut_add (D E : Mat m n) (q : Fin m ⊕ Fin n) :
    netOut (D + E) q = netOut D q + netOut E q := by
  match q with
  | .inl x => simp only [netOut, madd_apply, add_apply]; rw [sum_add]
  | .inr y => simp only [netOut, madd_apply, add_apply]; rw [sum_add]; grind

/-- A walk gives a signed array that moves one unit from its start to its end. -/
theorem Reach.array {Ω : Mask m n} {a : Vec m} {b : Vec n} {Z : Mat m n} (hZ : Routing Ω a b Z)
    {p q : Fin m ⊕ Fin n} (h : Reach Ω Z p q) :
    ∃ D : Mat m n, Supported Ω D ∧ (∀ i j, D i j < 0 → 0 < Z i j) ∧
      ∀ x, netOut D x = (if x = p then 1 else 0) - if x = q then 1 else 0 := by
  induction h with
  | refl =>
    refine ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ h => absurd h Rat.lt_irrefl, fun x => ?_⟩
    match x with
    | .inl x => simp only [netOut]; rw [sum_zero]; grind
    | .inr x => simp only [netOut]; rw [sum_zero]; grind
  | @fwd i j _ ho ih =>
    obtain ⟨D, h1, h2, h3⟩ := ih
    refine ⟨D + cell i j 1, fun x y hxy => ?_, fun x y hxy => ?_, fun x => ?_⟩
    · simp only [madd_apply, add_apply, cell, h1 x y hxy]
      split
      · split
        · next e1 e2 => subst e1; subst e2; rw [ho] at hxy; exact Bool.noConfusion hxy
        · grind
      · grind
    · refine h2 x y ?_
      simp only [madd_apply, add_apply, cell] at hxy
      split at hxy <;> (try split at hxy) <;> grind
    · rw [netOut_add, h3, netOut_cell]; grind
  | @back i j _ hz ih =>
    obtain ⟨D, h1, h2, h3⟩ := ih
    refine ⟨D + cell i j (-1), fun x y hxy => ?_, fun x y hxy => ?_, fun x => ?_⟩
    · simp only [madd_apply, add_apply, cell, h1 x y hxy]
      split
      · split
        · next e1 e2 =>
          subst e1; subst e2; rw [routing_obs hZ hz] at hxy; exact Bool.noConfusion hxy
        · grind
      · grind
    · by_cases hc : x = i ∧ y = j
      · rw [hc.1, hc.2]; exact hz
      · refine h2 x y ?_
        simp only [madd_apply, add_apply, cell] at hxy
        split at hxy <;> (try split at hxy) <;> grind
    · rw [netOut_add, h3, netOut_cell]
      by_cases e1 : x = .inl i <;> by_cases e2 : x = .inr j <;> simp only [e1, e2, ite_true,
        ite_false] <;> grind

/-- A finite family of conditions that hold for small positive numbers holds for one of them. -/
theorem exists_small {α : Type _} (l : List α) (P : α → Rat → Prop)
    (h : ∀ x, x ∈ l → ∃ e, 0 < e ∧ ∀ d, 0 < d → d ≤ e → P x d) :
    ∃ e, 0 < e ∧ ∀ x, x ∈ l → ∀ d, 0 < d → d ≤ e → P x d := by
  induction l with
  | nil => exact ⟨1, by decide, fun x hx => absurd hx (by simp)⟩
  | cons a l ih =>
    obtain ⟨e, he, h1⟩ := ih fun x hx => h x (by simp [hx])
    obtain ⟨f, hf, h2⟩ := h a (by simp)
    by_cases hef : e ≤ f
    · refine ⟨e, he, fun x hx d hd hde => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h2 d hd (Rat.le_trans hde hef)
      · exact h1 x hx d hd hde
    · refine ⟨f, hf, fun x hx d hd hde => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h2 d hd hde
      · exact h1 x hx d hd (by grind)

theorem small_step (z d : Rat) (hz : 0 < z) :
    ∃ e, 0 < e ∧ ∀ t, 0 < t → t ≤ e → 0 < z + t * d := by
  by_cases hd : 0 ≤ d
  · exact ⟨1, by decide, fun t ht _ => by have := Rat.mul_nonneg (Rat.le_of_lt ht) hd; grind⟩
  · have h1 : 0 < -d := by grind
    refine ⟨z / (2 * -d), div_pos' hz (by grind), fun t ht hte => ?_⟩
    rw [le_div_iff' (by grind)] at hte; grind

/-- Number of cells without flow. -/
def zeroCount (Z : Mat m n) : Nat :=
  (((List.finRange m).flatMap fun i => (List.finRange n).map fun j => (i, j))).countP
    fun c => decide (¬ 0 < Z c.1 c.2)

theorem mem_cells (i : Fin m) (j : Fin n) :
    (i, j) ∈ ((List.finRange m).flatMap fun i => (List.finRange n).map fun j => (i, j)) := by
  simp [List.mem_flatMap, List.mem_finRange]

/-- If a usable cell carries no flow, some routing has strictly larger support. -/
theorem augment {Ω : Mask m n} {a : Vec m} {b : Vec n} {Z : Mat m n} (hZ : Routing Ω a b Z)
    {i : Fin m} {j : Fin n} (ho : Ω i j = true) (hr : Reach Ω Z (.inr j) (.inl i))
    (h0 : ¬ 0 < Z i j) : ∃ Z', Routing Ω a b Z' ∧ zeroCount Z' < zeroCount Z := by
  obtain ⟨D, h1, h2, h3⟩ := hr.array hZ
  have hDij : 0 ≤ D i j := by
    apply Classical.byContradiction; intro h; exact h0 (h2 i j (by grind))
  have hnet : ∀ q, netOut (D + cell i j 1) q = 0 := fun q => by
    rw [netOut_add, h3, netOut_cell]; grind
  have hcell : ∀ x y, (D + cell i j 1) x y < 0 → 0 < Z x y := fun x y h => by
    refine h2 x y ?_
    simp only [madd_apply, add_apply, cell] at h
    split at h <;> (try split at h) <;> grind
  have hsup : Supported Ω (D + cell i j 1) := fun x y hxy => by
    simp only [madd_apply, add_apply, cell, h1 x y hxy]
    split
    · split
      · next e1 e2 => subst e1; subst e2; rw [ho] at hxy; exact Bool.noConfusion hxy
      · grind
    · grind
  have hij : 1 ≤ (D + cell i j 1) i j := by
    simp only [madd_apply, add_apply, cell, ite_true]; grind
  generalize D + cell i j 1 = E at hnet hcell hsup hij
  obtain ⟨e, he, h4⟩ := exists_small
    ((List.finRange m).flatMap fun i => (List.finRange n).map fun j => (i, j))
    (fun c t => 0 < Z c.1 c.2 → 0 < Z c.1 c.2 + t * E c.1 c.2) (fun c _ => by
      by_cases hz : 0 < Z c.1 c.2
      · obtain ⟨e, he, h⟩ := small_step _ (E c.1 c.2) hz
        exact ⟨e, he, fun d hd hde _ => h d hd hde⟩
      · exact ⟨1, by decide, fun _ _ _ h => absurd h hz⟩)
  have h5 : ∀ x y, 0 < Z x y → 0 < Z x y + e * E x y := fun x y =>
    h4 (x, y) (mem_cells x y) e he Rat.le_refl
  refine ⟨Z + e * E, ⟨fun x y => ?_, fun x y hxy => ?_, fun x => ?_, fun y => ?_⟩, ?_⟩
  · simp only [madd_apply, add_apply, msmul_apply, smul_apply]
    by_cases hE : E x y < 0
    · exact Rat.le_of_lt (h5 x y (hcell x y hE))
    · have := Rat.mul_nonneg (Rat.le_of_lt he) (b := E x y) (by grind)
      have := hZ.nonneg x y; grind
  · simp only [madd_apply, add_apply, msmul_apply, smul_apply, hZ.supp x y hxy, hsup x y hxy]
    grind
  · simp only [madd_apply, add_apply, msmul_apply, smul_apply]
    have := hnet (.inl x)
    simp only [netOut] at this
    rw [sum_add, sum_mul_left, hZ.row, this]; grind
  · simp only [madd_apply, add_apply, msmul_apply, smul_apply]
    have := hnet (.inr y)
    simp only [netOut] at this
    rw [sum_add, sum_mul_left, hZ.col]; grind
  · refine countP_lt_of (a := (i, j)) (fun c hc => ?_) (by simpa using h0) ?_ (mem_cells i j)
    · simp only [decide_eq_true_eq] at hc ⊢
      exact fun h => hc (h5 c.1 c.2 h)
    · have := Rat.mul_pos he (b := E i j) (by grind)
      have := hZ.nonneg i j
      simp only [decide_eq_false_iff_not, Classical.not_not, madd_apply, add_apply, msmul_apply,
        smul_apply]; grind

/-- Every weak Hall instance has a routing that is positive inside all its classes. -/
theorem exists_fullRouting {Ω : Mask m n} {a : Vec m} {b : Vec n} :
    ∀ (c : Nat) (Z : Mat m n), zeroCount Z ≤ c → Routing Ω a b Z → ∃ Z', FullRouting Ω a b Z' := by
  intro c
  induction c with
  | zero =>
    intro Z hc hZ
    refine ⟨Z, hZ, fun i j ho hr => Classical.byContradiction fun h0 => ?_⟩
    obtain ⟨Z', _, h⟩ := augment hZ ho hr h0; omega
  | succ c ih =>
    intro Z hc hZ
    by_cases hf : ∀ i j, Ω i j = true → Reach Ω Z (.inr j) (.inl i) → 0 < Z i j
    · exact ⟨Z, hZ, hf⟩
    · simp only [Classical.not_forall] at hf
      obtain ⟨i, j, ho, hr, h0⟩ := hf
      obtain ⟨Z', hZ', h⟩ := augment hZ ho hr h0
      exact ih Z' (by omega) hZ'

theorem Routing.toFull {Ω : Mask m n} {a : Vec m} {b : Vec n} {Z : Mat m n}
    (h : Routing Ω a b Z) : ∃ Z', FullRouting Ω a b Z' :=
  exists_fullRouting _ Z (Nat.le_refl _) h

/-- A full routing is positive wherever any routing is positive. -/
theorem FullRouting.max {Ω : Mask m n} {a : Vec m} {b : Vec n} {Z Z' : Mat m n}
    (h : FullRouting Ω a b Z) (h' : Routing Ω a b Z') {i : Fin m} {j : Fin n} (hij : 0 < Z' i j) :
    0 < Z i j := by
  refine h.full i j (routing_obs h' hij) (rowSel_iff.1 ?_)
  have A := stepClosed_balanced h.toRouting (P := Reach Ω Z (.inr j)) (fun _ _ h ho => h.fwd ho)
    (fun _ _ h hz => h.back hz)
  have hj : colSel (Reach Ω Z (.inr j)) j = true := colSel_iff.2 .refl
  generalize rowSel (Reach Ω Z (.inr j)) = S at *
  generalize colSel (Reach Ω Z (.inr j)) = T at *
  apply Classical.byContradiction
  intro hS
  have e1 : massOn a S = ∑ i, ∑ j, (if S i = true then Z' i j else 0) := fsum_congr fun i => by
    simp only [res_apply]; split
    · rw [h'.row]
    · rw [sum_zero]
  have e2 : massOn b T = ∑ i, ∑ j, (if T j = true then Z' i j else 0) := by
    rw [sum_comm]
    refine fsum_congr fun j => ?_
    simp only [res_apply]; split
    · rw [h'.col]
    · rw [sum_zero]
  have le : ∀ x y, (if S x = true then Z' x y else 0) ≤ if T y = true then Z' x y else 0 := by
    intro x y
    have := h'.nonneg x y
    by_cases hx : S x = true
    · by_cases ho : Ω x y = true
      · simp [hx, A.1 x y hx ho]
      · rw [h'.supp x y (by simpa using ho)]; simp
    · simp only [hx]; split <;> grind
  have : massOn a S < massOn b T := by
    rw [e1, e2]
    exact fsum_lt (fun x => fsum_le (le x)) ⟨i, fsum_lt (le i) ⟨j, by simp [hS, hj, hij]⟩⟩
  have := A.2; grind

/-! ### The loss of length controls differences inside a class -/

/-- Scaled values: `h j / v j` on columns and `(Y h) i / u i` on rows. -/
def scaled (u : Vec m) (v : Vec n) (Y : Mat m n) (h : Vec n) : Fin m ⊕ Fin n → Rat
  | .inl i => mv Y h i / u i
  | .inr j => h j / v j

/-- The mask of cells that carry flow. -/
def flowMask (Z : Mat m n) : Mask m n := fun i j => decide (0 < Z i j)

theorem FullRouting.linked {Ω : Mask m n} {a : Vec m} {b : Vec n} {Z : Mat m n}
    (h : FullRouting Ω a b Z) {p q : Fin m ⊕ Fin n} (h1 : Reach Ω Z p q) (h2 : Reach Ω Z q p) :
    Linked (flowMask Z) p q := by
  induction h1 with
  | refl => exact .refl _
  | @fwd i j h3 ho ih =>
    have h4 := ih ((Reach.refl.fwd ho).trans h2)
    exact h4.trans (.edge (by simpa [flowMask] using h.full i j ho (h2.trans h3)))
  | @back i j h3 hz ih =>
    have h4 := ih ((Reach.refl.back hz).trans h2)
    exact h4.trans (.symm (.edge (by simpa [flowMask] using hz)))

theorem sq_sum_le (a b : Rat) : (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have := sq_nonneg' (a - b); grind

/-- Along cells with flow, squared differences are bounded by a fixed multiple of the loss. -/
theorem linked_bound {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z : Mat m n}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hZ : Routing Ω (sqv u) (sqv v) Z)
    {p q : Fin m ⊕ Fin n} (h : Linked (flowMask Z) p q) :
    ∃ C : Rat, 0 ≤ C ∧ ∀ x : Vec n,
      (scaled u v (routeCert u v Z) x p - scaled u v (routeCert u v Z) x q) *
        (scaled u v (routeCert u v Z) x p - scaled u v (routeCert u v Z) x q) ≤
      C * (nsq x - nsq (mv (routeCert u v Z) x)) := by
  have hloss : ∀ x, 0 ≤ nsq x - nsq (mv (routeCert u v Z) x) := fun x => by
    have := (routeCert_bound hu hv hZ).2 x; grind
  induction h with
  | refl p => exact ⟨0, Rat.le_refl, fun x => by grind⟩
  | @edge i j hz =>
    have hz : 0 < Z i j := by simpa [flowMask] using hz
    refine ⟨(Z i j)⁻¹, Rat.le_of_lt (Rat.inv_pos.2 hz), fun x => ?_⟩
    have h1 := routeCert_loss hu hv hZ x
    simp only [scaled]
    generalize mv (routeCert u v Z) x = w at *
    have h0 : ∀ i j, 0 ≤ Z i j * ((x j / v j - w i / u i) * (x j / v j - w i / u i)) :=
      fun i j => Rat.mul_nonneg (hZ.nonneg i j) (sq_nonneg' _)
    have h2 := le_fsum (fun i => fsum_nonneg (h0 i)) i
    have h3 := le_fsum (h0 i) j
    rw [← h1] at h2
    have h4 := Rat.le_trans h3 h2
    generalize nsq x - nsq w = l at *
    have h5 := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hz)) (b := l - Z i j *
      ((x j / v j - w i / u i) * (x j / v j - w i / u i))) (by grind)
    have e : (Z i j)⁻¹ * (l - Z i j * ((x j / v j - w i / u i) * (x j / v j - w i / u i))) =
        (Z i j)⁻¹ * l - (x j / v j - w i / u i) * (x j / v j - w i / u i) := by grind
    rw [e] at h5; grind
  | symm _ ih =>
    obtain ⟨C, h1, h2⟩ := ih
    exact ⟨C, h1, fun x => by have := h2 x; grind⟩
  | @trans p q r _ _ ih1 ih2 =>
    obtain ⟨C, h1, h2⟩ := ih1
    obtain ⟨D, h3, h4⟩ := ih2
    refine ⟨2 * C + 2 * D, by grind, fun x => ?_⟩
    have h5 := h2 x
    have h6 := h4 x
    generalize scaled u v (routeCert u v Z) x p = a at *
    generalize scaled u v (routeCert u v Z) x q = b at *
    generalize scaled u v (routeCert u v Z) x r = c at *
    have := sq_sum_le (a - b) (b - c); grind

end

end HallGrassmannian
