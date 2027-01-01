/-
Finite graphs whose arcs carry identifiers: walks, simple cycles, and the classical alternative
"a potential exists, or some simple cycle has negative cost". Parallel arcs with equal ends and
equal cost stay distinct because their identifiers differ. This file is textbook material, kept
here so that the folder is self-contained.
-/
namespace QuotientDichotomy

/-- An arc with an identifier. -/
structure Arc (V K : Type) where
  id : Nat
  src : V
  cost : K
  dst : V

section Basic
variable {V K : Type}

/-- `IsWalk E a es b`: the arcs `es` lie in `E` and lead from `a` to `b`. -/
def IsWalk (E : Arc V K → Prop) : V → List (Arc V K) → V → Prop
  | a, [], b => a = b
  | a, e :: es, b => E e ∧ e.src = a ∧ IsWalk E e.dst es b

theorem IsWalk.append {E : Arc V K → Prop} {a b c : V} {p q : List (Arc V K)}
    (hp : IsWalk E a p b) (hq : IsWalk E b q c) : IsWalk E a (p ++ q) c := by
  induction p generalizing a with
  | nil => cases hp; exact hq
  | cons e p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2⟩

theorem IsWalk.split {E : Arc V K → Prop} {a c : V} {p q : List (Arc V K)}
    (h : IsWalk E a (p ++ q) c) : ∃ b, IsWalk E a p b ∧ IsWalk E b q c := by
  induction p generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons e p ih =>
    obtain ⟨b, h1, h2⟩ := ih h.2.2
    exact ⟨b, ⟨h.1, h.2.1, h1⟩, h2⟩

theorem IsWalk.mem {E : Arc V K → Prop} {a b : V} {es : List (Arc V K)}
    (h : IsWalk E a es b) : ∀ e ∈ es, E e := by
  induction es generalizing a with
  | nil => intro e he; cases he
  | cons x es ih =>
    intro e he
    cases he with
    | head => exact h.1
    | tail _ he => exact ih h.2.2 e he

theorem IsWalk.mono {E F : Arc V K → Prop} {a b : V} {es : List (Arc V K)}
    (h : IsWalk E a es b) (hF : ∀ e ∈ es, F e) : IsWalk F a es b := by
  induction es generalizing a with
  | nil => exact h
  | cons x es ih =>
    exact ⟨hF x (List.mem_cons_self ..), h.2.1,
      ih h.2.2 fun e he => hF e (List.mem_cons_of_mem _ he)⟩

/-- A closed walk with at least one arc that leaves every vertex at most once. -/
def SimpleCycle (E : Arc V K → Prop) (x : V) (c : List (Arc V K)) : Prop :=
  IsWalk E x c x ∧ c ≠ [] ∧ (c.map Arc.src).Nodup

theorem split_of_not_nodup {α β : Type} (g : α → β) {l : List α} (h : ¬ (l.map g).Nodup) :
    ∃ p e q f s, l = p ++ (e :: q) ++ (f :: s) ∧ g e = g f := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : g a ∈ l.map g
    · obtain ⟨f, hf, hg⟩ := List.mem_map.mp ha
      obtain ⟨q, s, rfl⟩ := List.append_of_mem hf
      exact ⟨[], a, q, f, s, by simp, hg.symm⟩
    · have : ¬ (l.map g).Nodup := fun h' => h (by simpa using ⟨by simpa using ha, h'⟩)
      obtain ⟨p, e, q, f, s, rfl, hg⟩ := ih this
      exact ⟨a :: p, e, q, f, s, by simp, hg⟩

/-- A walk that leaves some vertex twice contains a closed piece that can be cut out. -/
theorem IsWalk.cut {E : Arc V K → Prop} {a b : V} {es : List (Arc V K)}
    (h : IsWalk E a es b) (hn : ¬ (es.map Arc.src).Nodup) :
    ∃ p q s y, es = p ++ q ++ s ∧ q ≠ [] ∧ s ≠ [] ∧ IsWalk E y q y ∧ IsWalk E a (p ++ s) b := by
  obtain ⟨p, e, q, f, s, rfl, hg⟩ := split_of_not_nodup Arc.src hn
  obtain ⟨z, h1, h2⟩ := h.split
  obtain ⟨y, h3, h4⟩ := h1.split
  have e1 : e.src = y := h4.2.1
  have e2 : f.src = z := h2.2.1
  have : y = z := by rw [← e1, ← e2, hg]
  subst this
  exact ⟨p, e :: q, f :: s, y, rfl, by simp, by simp, h4, h3.append h2⟩

/-- All lists of length at most `k` over `E`. -/
def listsUpTo (E : List (Arc V K)) : Nat → List (List (Arc V K))
  | 0 => [[]]
  | k + 1 => [] :: E.flatMap fun e => (listsUpTo E k).map (e :: ·)

theorem mem_listsUpTo {E : List (Arc V K)} {k : Nat} {es : List (Arc V K)}
    (hlen : es.length ≤ k) (hE : ∀ e ∈ es, e ∈ E) : es ∈ listsUpTo E k := by
  induction k generalizing es with
  | zero =>
    have : es = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, listsUpTo]
  | succ k ih =>
    cases es with
    | nil => simp [listsUpTo]
    | cons e es =>
      simp only [listsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map]
      right
      refine ⟨e, hE e (List.mem_cons_self ..), es, ih ?_ ?_, rfl⟩
      · simpa using hlen
      · intro x hx; exact hE x (List.mem_cons_of_mem _ hx)

/-- Leaving each vertex at most once bounds the length by any list containing the sources. -/
theorem length_le_of_nodup {vs : List V} {es : List (Arc V K)}
    (hn : (es.map Arc.src).Nodup) (hv : ∀ e ∈ es, e.src ∈ vs) : es.length ≤ vs.length := by
  have := hn.length_le_of_subset (l₂ := vs) (by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hv e he)
  simpa using this

end Basic

section Ordered
variable {V K : Type} [LE K] [LT K] [Lean.Grind.IntModule K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

/-- Total cost. -/
def weight : List (Arc V K) → K
  | [] => 0
  | e :: es => e.cost + weight es

theorem weight_append (p q : List (Arc V K)) : weight (p ++ q) = weight p + weight q := by
  induction p with
  | nil => simp only [List.nil_append, weight]; grind
  | cons e p ih => simp only [List.cons_append, weight, ih]; grind

/-- A potential rises by at most the cost along every arc. -/
def IsPotential (E : Arc V K → Prop) (φ : V → K) : Prop := ∀ e, E e → φ e.dst ≤ φ e.src + e.cost

theorem IsPotential.walk {E : Arc V K → Prop} {φ : V → K} (hφ : IsPotential E φ) {a b : V}
    {es : List (Arc V K)} (h : IsWalk E a es b) : φ b ≤ φ a + weight es := by
  induction es generalizing a with
  | nil => cases h; simp only [weight]; grind
  | cons e es ih =>
    have h1 := ih h.2.2
    have h2 := hφ e h.1
    rw [h.2.1] at h2
    simp only [weight]; grind

/-- A potential makes every closed walk nonnegative. -/
theorem IsPotential.closed {E : Arc V K → Prop} {φ : V → K} (hφ : IsPotential E φ) {x : V}
    {c : List (Arc V K)} (h : IsWalk E x c x) : 0 ≤ weight c := by
  have := hφ.walk h; grind

/-- Every negative closed walk contains a negative simple cycle built from its own arcs. -/
theorem simple_of_negative {E : Arc V K → Prop} : ∀ (n : Nat) {x : V} {c : List (Arc V K)},
    c.length = n → IsWalk E x c x → weight c < 0 →
      ∃ y c', SimpleCycle E y c' ∧ weight c' < 0 ∧ ∀ e ∈ c', e ∈ c := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x c hn h hw
    have hne : c ≠ [] := by rintro rfl; simp only [weight] at hw; grind
    by_cases hnd : (c.map Arc.src).Nodup
    · exact ⟨x, c, ⟨h, hne, hnd⟩, hw, fun _ he => he⟩
    · obtain ⟨p, q, s, y, rfl, hq, hs, h1, h2⟩ := h.cut hnd
      have lq := List.length_pos_iff.mpr hq
      have ls := List.length_pos_iff.mpr hs
      simp only [List.length_append] at hn
      by_cases hneg : weight q < 0
      · obtain ⟨y', c', g1, g2, g3⟩ := ih q.length (by omega) rfl h1 hneg
        exact ⟨y', c', g1, g2, fun e he => by simp [g3 e he]⟩
      · have hps : weight (p ++ s) < 0 := by
          rw [weight_append, weight_append] at hw
          rw [weight_append]; grind
        obtain ⟨y', c', g1, g2, g3⟩ := ih (p ++ s).length (by simp; omega) rfl h2 hps
        refine ⟨y', c', g1, g2, fun e he => ?_⟩
        have := g3 e he
        simp only [List.mem_append] at this ⊢
        rcases this with h | h
        · exact .inl (.inl h)
        · exact .inr h

/-- Without negative closed walks, every walk can be shortened to one that leaves each vertex at
most once, at no extra cost. -/
theorem shorten {E : Arc V K → Prop} (hno : ∀ y q, IsWalk E y q y → 0 ≤ weight q) {a b : V} :
    ∀ (n : Nat) (es : List (Arc V K)), es.length = n → IsWalk E a es b →
      ∃ es', IsWalk E a es' b ∧ (es'.map Arc.src).Nodup ∧ weight es' ≤ weight es := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hn h
    by_cases hnd : (es.map Arc.src).Nodup
    · exact ⟨es, h, hnd, by grind⟩
    · obtain ⟨p, q, s, y, rfl, hq, _, h1, h2⟩ := h.cut hnd
      have lq := List.length_pos_iff.mpr hq
      simp only [List.length_append] at hn
      obtain ⟨es', g1, g2, g3⟩ := ih (p ++ s).length (by simp; omega) _ rfl h2
      refine ⟨es', g1, g2, ?_⟩
      have := hno y q h1
      rw [weight_append] at g3
      rw [weight_append, weight_append]; grind

theorem exists_min_on {α : Type} (f : α → K) (P : α → Prop) (l : List α) (h : ∃ x ∈ l, P x) :
    ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → f x ≤ f y := by
  classical
  induction l with
  | nil => obtain ⟨x, hx, _⟩ := h; cases hx
  | cons a l ih =>
    by_cases hl : ∃ x ∈ l, P x
    · obtain ⟨x, hx, hP, hmin⟩ := ih hl
      by_cases ha : P a ∧ f a ≤ f x
      · refine ⟨a, List.mem_cons_self .., ha.1, ?_⟩
        intro y hy hPy
        rcases List.mem_cons.mp hy with hy | hy
        · subst hy; grind
        · have := hmin y hy hPy; grind
      · refine ⟨x, List.mem_cons_of_mem _ hx, hP, ?_⟩
        intro y hy hPy
        rcases List.mem_cons.mp hy with hy | hy
        · subst hy
          have : ¬ f y ≤ f x := fun h => ha ⟨hPy, h⟩
          grind
        · exact hmin y hy hPy
    · obtain ⟨x, hx, hP⟩ := h
      rcases List.mem_cons.mp hx with hx | hx
      · subst hx
        refine ⟨x, List.mem_cons_self .., hP, ?_⟩
        intro y hy hPy
        rcases List.mem_cons.mp hy with hy | hy
        · subst hy; grind
        · exact absurd ⟨y, hy, hPy⟩ hl
      · exact absurd ⟨x, hx, hP⟩ hl

/-- **Potentials and simple cycles.** A finite graph has a potential exactly when no simple cycle
has negative cost. -/
theorem potential_iff_simple (E : List (Arc V K)) :
    (∃ φ, IsPotential (· ∈ E) φ) ↔ ∀ x c, SimpleCycle (· ∈ E) x c → 0 ≤ weight c := by
  constructor
  · rintro ⟨φ, hφ⟩ x c h; exact hφ.closed h.1
  · intro hs
    have hno : ∀ y q, IsWalk (· ∈ E) y q y → 0 ≤ weight q := by
      intro y q h
      apply Classical.byContradiction
      intro hneg
      obtain ⟨y', c', g1, g2, _⟩ := simple_of_negative _ rfl h (by grind)
      have := hs y' c' g1; grind
    have key : ∀ b, ∃ es, (∃ a, IsWalk (· ∈ E) a es b) ∧
        ∀ a' es', IsWalk (· ∈ E) a' es' b → weight es ≤ weight es' := by
      intro b
      obtain ⟨es, _, ⟨a, ha⟩, hmin⟩ := exists_min_on (weight (V := V) (K := K))
        (fun es => ∃ a, IsWalk (· ∈ E) a es b) (listsUpTo E (E.map Arc.src).length)
        ⟨[], mem_listsUpTo (Nat.zero_le _) (by simp), b, rfl⟩
      refine ⟨es, ⟨a, ha⟩, fun a' es' h' => ?_⟩
      obtain ⟨es'', g1, g2, g3⟩ := shorten hno _ es' rfl h'
      have hl := length_le_of_nodup (vs := E.map Arc.src) g2
        fun e he => List.mem_map.mpr ⟨e, g1.mem e he, rfl⟩
      have := hmin es'' (mem_listsUpTo hl g1.mem) ⟨a', g1⟩
      grind
    refine ⟨fun b => weight (Classical.choose (key b)), ?_⟩
    intro e he
    obtain ⟨⟨a, h1⟩, _⟩ := Classical.choose_spec (key e.src)
    have h2 := (Classical.choose_spec (key e.dst)).2
    have hstep : IsWalk (· ∈ E) e.src [e] e.dst := ⟨he, rfl, rfl⟩
    have := h2 _ _ (h1.append hstep)
    rw [weight_append] at this
    simp only [weight] at this
    grind

end Ordered
end QuotientDichotomy
