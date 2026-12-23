/-
Finite weighted digraphs over any linearly ordered abelian group (`Int`, `Rat`, ...):
walks, potentials, and the potential / short negative cycle alternative.

This file is classical (Bellman-Ford / Karp style cycle-potential duality). It is
proved here from Lean's `Init` only, with an explicit bound on the cycle length.
-/

namespace ExcursionDeficit

/-- A weighted directed edge. Parallel edges with different weights are allowed. -/
structure Edge (V K : Type) where
  src : V
  wt : K
  dst : V

section Basic
variable {V K : Type}

/-- `IsWalk E a es b`: the edge list `es` runs from `a` to `b` using edges of `E`. -/
def IsWalk (E : Edge V K → Prop) : V → List (Edge V K) → V → Prop
  | a, [], b => a = b
  | a, e :: es, b => E e ∧ e.src = a ∧ IsWalk E e.dst es b

theorem isWalk_append {E : Edge V K → Prop} {a b c : V} {p q : List (Edge V K)}
    (hp : IsWalk E a p b) (hq : IsWalk E b q c) : IsWalk E a (p ++ q) c := by
  induction p generalizing a with
  | nil => cases hp; exact hq
  | cons e p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2⟩

theorem isWalk_split {E : Edge V K → Prop} {a c : V} {p q : List (Edge V K)}
    (h : IsWalk E a (p ++ q) c) : ∃ b, IsWalk E a p b ∧ IsWalk E b q c := by
  induction p generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons e p ih =>
    obtain ⟨b, h1, h2⟩ := ih h.2.2
    exact ⟨b, ⟨h.1, h.2.1, h1⟩, h2⟩

theorem isWalk_mem {E : Edge V K → Prop} {a b : V} {es : List (Edge V K)}
    (h : IsWalk E a es b) : ∀ e ∈ es, E e := by
  induction es generalizing a with
  | nil => intro e he; cases he
  | cons x es ih =>
    intro e he
    cases he with
    | head => exact h.1
    | tail _ he => exact ih h.2.2 e he

theorem isWalk_mono {E F : Edge V K → Prop} {a b : V} {es : List (Edge V K)}
    (h : IsWalk E a es b) (hF : ∀ e ∈ es, F e) : IsWalk F a es b := by
  induction es generalizing a with
  | nil => exact h
  | cons x es ih =>
    exact ⟨hF x (List.mem_cons_self ..), h.2.1,
      ih h.2.2 fun e he => hF e (List.mem_cons_of_mem _ he)⟩

/-- Vertices visited by a walk that starts at `a`. -/
def visits (a : V) (es : List (Edge V K)) : List V := a :: es.map Edge.dst

theorem visit_split {E : Edge V K → Prop} {a b x : V} {es : List (Edge V K)}
    (h : IsWalk E a es b) (hx : x ∈ visits a es) :
    ∃ p s, es = p ++ s ∧ IsWalk E a p x ∧ IsWalk E x s b := by
  induction es generalizing a with
  | nil =>
    simp [visits] at hx
    subst hx
    exact ⟨[], [], rfl, rfl, h⟩
  | cons e es ih =>
    simp only [visits, List.map_cons, List.mem_cons] at hx
    rcases hx with hx | hx
    · subst hx; exact ⟨[], e :: es, rfl, rfl, h⟩
    · obtain ⟨p, s, h1, h2, h3⟩ := ih h.2.2 (by simpa [visits] using hx)
      exact ⟨e :: p, s, by simp [h1], ⟨h.1, h.2.1, h2⟩, h3⟩

/-- A walk either never repeats a vertex or contains a nonempty closed piece. -/
theorem nodup_or_closed {E : Edge V K → Prop} {a b : V} {es : List (Edge V K)}
    (h : IsWalk E a es b) :
    (visits a es).Nodup ∨
      ∃ p c s x, es = p ++ c ++ s ∧ c ≠ [] ∧
        IsWalk E a p x ∧ IsWalk E x c x ∧ IsWalk E x s b := by
  classical
  induction es generalizing a with
  | nil => left; simp [visits]
  | cons e es ih =>
    rcases ih h.2.2 with hn | ⟨p, c, s, x, h1, h2, h3, h4, h5⟩
    · by_cases ha : a ∈ visits e.dst es
      · right
        obtain ⟨p, s, h1, h2, h3⟩ := visit_split h.2.2 ha
        exact ⟨[], e :: p, s, a, by simp [h1], by simp, rfl, ⟨h.1, h.2.1, h2⟩, h3⟩
      · left
        exact List.nodup_cons.mpr ⟨ha, hn⟩
    · right
      exact ⟨e :: p, c, s, x, by simp [h1], h2, ⟨h.1, h.2.1, h3⟩, h4, h5⟩

/-- Every edge has both endpoints in the vertex list `vs`. -/
def EndsIn (E : Edge V K → Prop) (vs : List V) : Prop :=
  ∀ e, E e → e.src ∈ vs ∧ e.dst ∈ vs

theorem visits_subset {E : Edge V K → Prop} {vs : List V} (hE : EndsIn E vs)
    {a b : V} {es : List (Edge V K)} (h : IsWalk E a es b) (hne : es ≠ []) :
    ∀ x ∈ visits a es, x ∈ vs := by
  intro x hx
  simp only [visits, List.mem_cons, List.mem_map] at hx
  rcases hx with hx | ⟨e, he, hx⟩
  · cases es with
    | nil => exact absurd rfl hne
    | cons e es => rw [hx, ← h.2.1]; exact (hE e h.1).1
  · rw [← hx]; exact (hE e (isWalk_mem h e he)).2

/-- Pigeonhole: a walk with at least `|vs|` edges contains a closed piece with
at most `|vs|` edges. -/
theorem short_closed_of_long {E : Edge V K → Prop} {vs : List V} (hE : EndsIn E vs)
    {a b : V} {es : List (Edge V K)} (h : IsWalk E a es b)
    (hne : es ≠ []) (hlen : vs.length ≤ es.length) :
    ∃ p c s x, es = p ++ c ++ s ∧ c ≠ [] ∧ c.length ≤ vs.length ∧
      IsWalk E a p x ∧ IsWalk E x c x ∧ IsWalk E x s b := by
  have hvs : 0 < vs.length := by
    cases es with
    | nil => exact absurd rfl hne
    | cons e es => exact List.length_pos_of_mem (hE e h.1).1
  have hsplit : es = es.take vs.length ++ es.drop vs.length := (List.take_append_drop ..).symm
  rw [hsplit] at h
  obtain ⟨m, h1, h2⟩ := isWalk_split h
  have hl : (es.take vs.length).length = vs.length := by
    rw [List.length_take]; omega
  have hne' : es.take vs.length ≠ [] := by
    intro h0; rw [h0] at hl; simp at hl; omega
  rcases nodup_or_closed h1 with hn | ⟨p, c, s, x, e1, e2, e3, e4, e5⟩
  · have := hn.length_le_of_subset (visits_subset hE h1 hne')
    simp [visits] at this
    omega
  · refine ⟨p, c, s ++ es.drop vs.length, x, ?_, e2, ?_, e3, e4, isWalk_append e5 h2⟩
    · calc es = es.take vs.length ++ es.drop vs.length := hsplit
        _ = _ := by rw [e1]; simp [List.append_assoc]
    · have := congrArg List.length e1
      simp only [List.length_append] at this
      omega

/-- All edge lists of length at most `k` over the list `E`. -/
def listsUpTo (E : List (Edge V K)) : Nat → List (List (Edge V K))
  | 0 => [[]]
  | k + 1 => [] :: E.flatMap fun e => (listsUpTo E k).map (e :: ·)

theorem mem_listsUpTo {E : List (Edge V K)} {k : Nat} {es : List (Edge V K)}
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

end Basic

section Ordered
variable {V K : Type} [LE K] [LT K] [Lean.Grind.IntModule K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

/-- Total weight of an edge list. -/
def weight : List (Edge V K) → K
  | [] => 0
  | e :: es => e.wt + weight es

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K] in
theorem weight_append (p q : List (Edge V K)) :
    weight (p ++ q) = weight p + weight q := by
  induction p with
  | nil => simp only [List.nil_append, weight]; grind
  | cons e p ih => simp only [List.cons_append, weight, ih]; grind

/-- A potential: along every edge it rises by at most the edge weight. -/
def IsPotential (E : Edge V K → Prop) (φ : V → K) : Prop :=
  ∀ e, E e → φ e.dst ≤ φ e.src + e.wt

/-- Weak duality: a potential bounds every walk weight from below. -/
theorem potential_le_walk {E : Edge V K → Prop} {φ : V → K} (hφ : IsPotential E φ)
    {a b : V} {es : List (Edge V K)} (h : IsWalk E a es b) :
    φ b ≤ φ a + weight es := by
  induction es generalizing a with
  | nil => cases h; simp only [weight]; grind
  | cons e es ih =>
    have h1 := ih h.2.2
    have h2 := hφ e h.1
    rw [h.2.1] at h2
    simp only [weight]
    grind

/-- No nonempty closed walk with at most `N` edges has negative weight. -/
def NoShortNegCycle (E : Edge V K → Prop) (N : Nat) : Prop :=
  ∀ x c, IsWalk E x c x → c ≠ [] → c.length ≤ N → 0 ≤ weight c

/-- Cutting closed pieces out: a walk can be replaced by one with fewer than
`|vs|` edges and no larger weight. -/
theorem shorten {E : Edge V K → Prop} {vs : List V} (hE : EndsIn E vs)
    (hno : NoShortNegCycle E vs.length) {a b : V} :
    ∀ (n : Nat) (es : List (Edge V K)), es.length = n → IsWalk E a es b →
      ∃ es', IsWalk E a es' b ∧ es'.length ≤ vs.length - 1 ∧ weight es' ≤ weight es := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hn h
    by_cases hs : es.length ≤ vs.length - 1
    · exact ⟨es, h, hs, by grind⟩
    · have hne : es ≠ [] := by intro h0; simp [h0] at hs
      obtain ⟨p, c, s, x, h1, h2, h3, h4, h5, h6⟩ :=
        short_closed_of_long hE h hne (by omega)
      have hc : 0 < c.length := List.length_pos_iff.mpr h2
      have hl : es.length = p.length + c.length + s.length := by
        rw [h1]; simp [Nat.add_assoc]
      obtain ⟨es', g1, g2, g3⟩ := ih (p ++ s).length (by simp; omega) (p ++ s) rfl
        (isWalk_append h4 h6)
      refine ⟨es', g1, g2, ?_⟩
      have h0 := hno x c h5 h2 h3
      have hw : weight es = weight p + weight c + weight s := by
        rw [h1, weight_append, weight_append]
      have hw' := weight_append p s
      grind

theorem exists_min_on {α : Type} (f : α → K) (P : α → Prop) (l : List α)
    (h : ∃ x ∈ l, P x) : ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → f x ≤ f y := by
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

/-- Attained minimum: with no short negative cycle, the least weight among walks
whose endpoints satisfy `R` is reached by a walk with fewer than `|vs|` edges. -/
theorem exists_least_walk {E : List (Edge V K)} {vs : List V}
    (hE : EndsIn (· ∈ E) vs) (hno : NoShortNegCycle (· ∈ E) vs.length)
    (R : V → V → Prop) (hex : ∃ a es b, R a b ∧ IsWalk (· ∈ E) a es b) :
    ∃ a es b, R a b ∧ IsWalk (· ∈ E) a es b ∧ es.length ≤ vs.length - 1 ∧
      ∀ a' es' b', R a' b' → IsWalk (· ∈ E) a' es' b' → weight es ≤ weight es' := by
  obtain ⟨a0, es0, b0, hR0, h0⟩ := hex
  obtain ⟨e1, w1, l1, _⟩ := shorten hE hno _ es0 rfl h0
  obtain ⟨es, hmem, ⟨a, b, hR, hw, hl⟩, hmin⟩ := exists_min_on (weight (V := V) (K := K))
    (fun es => ∃ a b, R a b ∧ IsWalk (· ∈ E) a es b ∧ es.length ≤ vs.length - 1)
    (listsUpTo E (vs.length - 1))
    ⟨e1, mem_listsUpTo l1 (isWalk_mem w1), a0, b0, hR0, w1, l1⟩
  refine ⟨a, es, b, hR, hw, hl, ?_⟩
  intro a' es' b' hR' h'
  obtain ⟨e2, w2, l2, m2⟩ := shorten hE hno _ es' rfl h'
  have := hmin e2 (mem_listsUpTo l2 (isWalk_mem w2)) ⟨a', b', hR', w2, l2⟩
  grind

/-- With no negative closed walk of at most `|vs|` edges, a potential exists. -/
theorem exists_potential {E : List (Edge V K)} {vs : List V}
    (hE : EndsIn (· ∈ E) vs) (hno : NoShortNegCycle (· ∈ E) vs.length) :
    ∃ φ : V → K, IsPotential (· ∈ E) φ := by
  have key : ∀ b, ∃ es, (∃ a, IsWalk (· ∈ E) a es b) ∧
      ∀ a' es', IsWalk (· ∈ E) a' es' b → weight es ≤ weight es' := by
    intro b
    obtain ⟨a, es, b', rfl, h1, _, h2⟩ :=
      exists_least_walk hE hno (fun _ b' => b' = b) ⟨b, [], b, rfl, rfl⟩
    exact ⟨es, ⟨a, h1⟩, fun a' es' h => h2 a' es' b' rfl h⟩
  refine ⟨fun b => weight (Classical.choose (key b)), ?_⟩
  intro e he
  obtain ⟨⟨a, hs⟩, _⟩ := Classical.choose_spec (key e.src)
  have hd := (Classical.choose_spec (key e.dst)).2
  have hstep : IsWalk (· ∈ E) e.src [e] e.dst := ⟨he, rfl, rfl⟩
  have := hd _ _ (isWalk_append hs hstep)
  rw [weight_append] at this
  simp only [weight] at this
  grind

/-- Exact alternative on a finite graph: a potential, or a negative closed walk
with at most `|vs|` edges. -/
theorem potential_or_negCycle {E : List (Edge V K)} {vs : List V}
    (hE : EndsIn (· ∈ E) vs) :
    (∃ φ : V → K, IsPotential (· ∈ E) φ) ∨
      ∃ x c, IsWalk (· ∈ E) x c x ∧ c ≠ [] ∧ c.length ≤ vs.length ∧ weight c < 0 := by
  classical
  by_cases h : NoShortNegCycle (· ∈ E) vs.length
  · exact Or.inl (exists_potential hE h)
  · right
    simp only [NoShortNegCycle, Classical.not_forall] at h
    obtain ⟨x, c, h1, h2, h3, h4⟩ := h
    exact ⟨x, c, h1, h2, h3, by grind⟩

/-- The two alternatives exclude each other. -/
theorem no_negCycle_of_potential {E : Edge V K → Prop} {φ : V → K}
    (hφ : IsPotential E φ) {x : V} {c : List (Edge V K)} (h : IsWalk E x c x) :
    0 ≤ weight c := by
  have := potential_le_walk hφ h
  grind

end Ordered
end ExcursionDeficit
