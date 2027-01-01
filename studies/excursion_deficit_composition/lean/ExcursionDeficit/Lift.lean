/-
The excursion lift: vertices carry a counter that records how many negative
edges have just been taken in a row. A counter above `L` is not allowed.
-/
import ExcursionDeficit.Walk

namespace ExcursionDeficit

section
variable {V K : Type} [LE K] [LT K] [DecidableLT K] [Lean.Grind.IntModule K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

/-- Counter update: a negative edge adds one, any other edge resets to zero. -/
def bump (i : Nat) (w : K) : Nat := if w < 0 then i + 1 else 0

/-- Every run of consecutive negative edges in `es` has length at most `L`. -/
def ExcursionBounded (L : Nat) (es : List (Edge V K)) : Prop :=
  ∀ p r s, es = p ++ r ++ s → (∀ e ∈ r, e.wt < 0) → r.length ≤ L

/-- The counter starts at `i`, never passes `L`, and ends at `j`. -/
def RunOK (L : Nat) : Nat → List (Edge V K) → Nat → Prop
  | i, [], j => i = j
  | i, e :: es, j => bump i e.wt ≤ L ∧ RunOK L (bump i e.wt) es j

/-- Forget the counters of a lifted edge. -/
def proj (f : Edge (V × Nat) K) : Edge V K := ⟨f.src.1, f.wt, f.dst.1⟩

/-- Lifted edge relation on `V × {0, ..., L}`. -/
def LiftRel (L : Nat) (E : Edge V K → Prop) (f : Edge (V × Nat) K) : Prop :=
  E (proj f) ∧ f.src.2 ≤ L ∧ f.dst.2 ≤ L ∧ f.dst.2 = bump f.src.2 f.wt

/-- Lifted copies of one edge. -/
def liftEdge (L : Nat) (e : Edge V K) : List (Edge (V × Nat) K) :=
  ((List.range (L + 1)).filter fun i => decide (bump i e.wt ≤ L)).map
    fun i => ⟨(e.src, i), e.wt, (e.dst, bump i e.wt)⟩

/-- The finite lifted edge list. -/
def liftList (L : Nat) (E : List (Edge V K)) : List (Edge (V × Nat) K) :=
  E.flatMap (liftEdge L)

/-- The finite lifted vertex list. -/
def liftVerts (L : Nat) (vs : List V) : List (V × Nat) :=
  vs.flatMap fun v => (List.range (L + 1)).map fun i => (v, i)

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
theorem mem_liftList {L : Nat} {E : List (Edge V K)} {f : Edge (V × Nat) K} :
    f ∈ liftList L E ↔ LiftRel L (· ∈ E) f := by
  simp only [liftList, liftEdge, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq, LiftRel]
  constructor
  · rintro ⟨e, he, i, ⟨hi, hb⟩, rfl⟩
    exact ⟨he, Nat.lt_succ_iff.mp hi, hb, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨proj f, h1, f.src.2, ⟨by omega, ?_⟩, ?_⟩
    · simp only [proj]; omega
    · obtain ⟨⟨a, i⟩, w, ⟨b, j⟩⟩ := f
      simp only at h4
      subst h4
      rfl

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
/-- Size of the lifted system: at most `(L + 1) * |E|` inequalities. -/
theorem length_liftList_le (L : Nat) (E : List (Edge V K)) :
    (liftList L E).length ≤ (L + 1) * E.length := by
  induction E with
  | nil => simp [liftList]
  | cons e E ih =>
    have h1 : (liftEdge L e).length ≤ L + 1 := by
      simp only [liftEdge, List.length_map]
      exact Nat.le_trans (List.length_filter_le ..) (by simp)
    have h2 : (liftList L (e :: E)).length = (liftEdge L e).length + (liftList L E).length := by
      simp [liftList]
    rw [h2, List.length_cons, Nat.mul_succ]
    omega

theorem length_liftVerts (L : Nat) (vs : List V) :
    (liftVerts L vs).length = (L + 1) * vs.length := by
  induction vs with
  | nil => simp [liftVerts]
  | cons v vs ih =>
    have h2 : (liftVerts L (v :: vs)).length = (L + 1) + (liftVerts L vs).length := by
      simp [liftVerts]
    rw [h2, ih, List.length_cons, Nat.mul_succ]
    omega

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
theorem liftList_endsIn {L : Nat} {E : List (Edge V K)} {vs : List V}
    (hE : EndsIn (· ∈ E) vs) : EndsIn (· ∈ liftList L E) (liftVerts L vs) := by
  intro f hf
  obtain ⟨h1, h2, h3, _⟩ := mem_liftList.mp hf
  have h := hE _ h1
  simp only [liftVerts, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨⟨f.src.1, h.1, f.src.2, by omega, rfl⟩, ⟨f.dst.1, h.2, f.dst.2, by omega, rfl⟩⟩

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
/-- A lifted walk forgets to a walk whose counter stays within `L`. -/
theorem walk_of_lift {L : Nat} {E : Edge V K → Prop} {a b : V × Nat}
    {fs : List (Edge (V × Nat) K)} (h : IsWalk (LiftRel L E) a fs b) :
    IsWalk E a.1 (fs.map proj) b.1 ∧ RunOK L a.2 (fs.map proj) b.2 := by
  induction fs generalizing a with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
    subst h5
    obtain ⟨g1, g2⟩ := ih h6
    have hw : (proj f).wt = f.wt := rfl
    refine ⟨⟨h1, rfl, g1⟩, ?_, ?_⟩
    · show bump f.src.2 f.wt ≤ L
      omega
    · show RunOK L (bump f.src.2 f.wt) _ _
      rw [← h4]; exact g2

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
/-- Conversely every such walk lifts. -/
theorem lift_of_walk {L : Nat} {E : Edge V K → Prop} {a b : V} {i j : Nat}
    {es : List (Edge V K)} (hi : i ≤ L) (h : IsWalk E a es b) (hr : RunOK L i es j) :
    ∃ fs, IsWalk (LiftRel L E) (a, i) fs (b, j) ∧ fs.map proj = es := by
  induction es generalizing a i with
  | nil => cases h; cases hr; exact ⟨[], rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨h1, h2, h3⟩ := h
    subst h2
    obtain ⟨fs, g1, g2⟩ := ih hr.1 h3 hr.2
    refine ⟨⟨(e.src, i), e.wt, (e.dst, bump i e.wt)⟩ :: fs, ⟨⟨h1, hi, hr.1, rfl⟩, rfl, g1⟩, ?_⟩
    simp [g2, proj]

omit [LE K] [LT K] [DecidableLT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedAdd K] in
theorem weight_map_proj (fs : List (Edge (V × Nat) K)) :
    weight (fs.map proj) = weight fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons, weight, ih]; rfl

omit [LE K] [DecidableLT K] [Lean.Grind.OrderedAdd K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] in
theorem ExcursionBounded.tail {L : Nat} {e : Edge V K} {es : List (Edge V K)}
    (h : ExcursionBounded L (e :: es)) : ExcursionBounded L es := by
  intro p r s he hr
  exact h (e :: p) r s (by simp [he]) hr

omit [LE K] [Lean.Grind.OrderedAdd K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
theorem runOK_of_prefix {L : Nat} {es : List (Edge V K)} :
    ∀ {i : Nat}, i ≤ L → ExcursionBounded L es →
      (∀ r s, es = r ++ s → (∀ e ∈ r, e.wt < 0) → i + r.length ≤ L) →
      ∃ j, j ≤ L ∧ RunOK L i es j := by
  induction es with
  | nil => intro i hi _ _; exact ⟨i, hi, rfl⟩
  | cons e es ih =>
    intro i hi hb hp
    by_cases hw : e.wt < 0
    · have h1 : bump i e.wt = i + 1 := by simp [bump, hw]
      have h2 : i + 1 ≤ L := by
        have := hp [e] es rfl (by intro x hx; simp at hx; rw [hx]; exact hw)
        simpa using this
      obtain ⟨j, hj, hr⟩ := ih (i := i + 1) h2 hb.tail (by
        intro r s he hr
        have := hp (e :: r) s (by simp [he]) (by
          intro x hx
          rcases List.mem_cons.mp hx with hx | hx
          · rw [hx]; exact hw
          · exact hr x hx)
        simp at this; omega)
      exact ⟨j, hj, by rw [h1]; exact h2, by rw [h1]; exact hr⟩
    · have h1 : bump i e.wt = 0 := by simp [bump, hw]
      obtain ⟨j, hj, hr⟩ := ih (i := 0) (Nat.zero_le _) hb.tail (by
        intro r s he hr
        have := hb [e] r s (by simp [he]) hr
        omega)
      exact ⟨j, hj, by rw [h1]; exact Nat.zero_le _, by rw [h1]; exact hr⟩

omit [LE K] [Lean.Grind.OrderedAdd K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
theorem prefix_of_runOK {L : Nat} {es : List (Edge V K)} :
    ∀ {i j : Nat}, i ≤ L → RunOK L i es j →
      (∀ r s, es = r ++ s → (∀ e ∈ r, e.wt < 0) → i + r.length ≤ L) := by
  induction es with
  | nil =>
    intro i j hi _ r s he _
    have : r = [] := (List.append_eq_nil_iff.mp he.symm).1
    simp [this, hi]
  | cons e es ih =>
    intro i j hi hr r s he hneg
    cases r with
    | nil => simpa using hi
    | cons x r =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hw := hneg e (List.mem_cons_self ..)
      have h1 : bump i e.wt = i + 1 := by simp [bump, hw]
      obtain ⟨g1, g2⟩ := hr
      rw [h1] at g1 g2
      have := ih g1 g2 r s he fun y hy => hneg y (List.mem_cons_of_mem _ hy)
      simp; omega

omit [LE K] [Lean.Grind.OrderedAdd K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
theorem bounded_of_runOK {L : Nat} {es : List (Edge V K)} :
    ∀ {i j : Nat}, i ≤ L → RunOK L i es j → ExcursionBounded L es := by
  induction es with
  | nil =>
    intro i j _ _ p r s he _
    have := congrArg List.length he
    simp at this; omega
  | cons e es ih =>
    intro i j hi hr p r s he hneg
    cases p with
    | nil =>
      have := prefix_of_runOK hi hr r s (by simpa using he) hneg
      omega
    | cons x p =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact ih hr.1 hr.2 p r s he.2 hneg

omit [LE K] [Lean.Grind.OrderedAdd K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
/-- The counter form and the run form of the excursion bound agree. -/
theorem excursionBounded_iff {L : Nat} {es : List (Edge V K)} :
    ExcursionBounded L es ↔ ∃ j, j ≤ L ∧ RunOK L 0 es j := by
  constructor
  · intro h
    refine runOK_of_prefix (Nat.zero_le _) h ?_
    intro r s he hr
    have := h [] r s (by simpa using he) hr
    omega
  · rintro ⟨j, _, h⟩
    exact bounded_of_runOK (Nat.zero_le _) h

omit [LE K] [Lean.Grind.OrderedAdd K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
theorem runOK_append {L : Nat} {p q : List (Edge V K)} {i j k : Nat}
    (hp : RunOK L i p j) (hq : RunOK L j q k) : RunOK L i (p ++ q) k := by
  induction p generalizing i with
  | nil => cases hp; exact hq
  | cons e p ih => exact ⟨hp.1, ih hp.2⟩

omit [LE K] [Lean.Grind.OrderedAdd K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
theorem runOK_split {L : Nat} {p q : List (Edge V K)} {i k : Nat}
    (h : RunOK L i (p ++ q) k) : ∃ j, RunOK L i p j ∧ RunOK L j q k := by
  induction p generalizing i with
  | nil => exact ⟨i, rfl, h⟩
  | cons e p ih =>
    obtain ⟨j, h1, h2⟩ := ih h.2
    exact ⟨j, ⟨h.1, h1⟩, h2⟩

omit [LE K] [Lean.Grind.OrderedAdd K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
/-- Once a nonnegative edge is taken, the end counter forgets the start counter. -/
theorem runOK_end_unique {L : Nat} {es : List (Edge V K)} (hx : ∃ e ∈ es, ¬ e.wt < 0) :
    ∀ {i i' j j' : Nat}, RunOK L i es j → RunOK L i' es j' → j = j' := by
  have det : ∀ (es : List (Edge V K)) {i j j' : Nat}, RunOK L i es j → RunOK L i es j' → j = j' := by
    intro es
    induction es with
    | nil => intro i j j' h h'; cases h; cases h'; rfl
    | cons e es ih => intro i j j' h h'; exact ih h.2 h'.2
  induction es with
  | nil => obtain ⟨e, he, _⟩ := hx; cases he
  | cons e es ih =>
    intro i i' j j' h h'
    by_cases hw : e.wt < 0
    · refine ih ?_ h.2 h'.2
      obtain ⟨x, hx, hxw⟩ := hx
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx] at hxw; exact absurd hw hxw
      · exact ⟨x, hx, hxw⟩
    · have e1 : bump i e.wt = 0 := by simp [bump, hw]
      have e2 : bump i' e.wt = 0 := by simp [bump, hw]
      have h1 := h.2
      have h2 := h'.2
      rw [e1] at h1; rw [e2] at h2
      exact det es h1 h2

end
end ExcursionDeficit
