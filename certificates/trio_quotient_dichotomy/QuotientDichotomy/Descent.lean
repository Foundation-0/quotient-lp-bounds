/-
When does a potential on a quotient say something about the original graph, and conversely?

A potential for a cost relation `C` is a function `p` with `p y ≤ p x + c` on every arc. In the
capped model a counter records how many negative arcs were just taken in a row; arcs that would
push it above `L` are disabled, and every nonnegative arc resets it.
Costs live in any linearly ordered abelian group.
-/
namespace QuotientDichotomy

section
variable {S Q K : Type} [LE K] [LT K] [Lean.Grind.IntModule K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

/-- `p` rises by at most the cost along every arc. -/
def Pot {V : Type} (E : V → V → K → Prop) (p : V → K) : Prop :=
  ∀ x y c, E x y c → p y ≤ p x + c

/-- The graph with a counter of consecutive negative arcs, capped at `L`. -/
def Capped [DecidableLT K] {V : Type} (L : Nat) (E : V → V → K → Prop) (x y : V × Nat) (c : K) :
    Prop :=
  E x.1 y.1 c ∧ x.2 ≤ L ∧ y.2 ≤ L ∧ y.2 = if c < 0 then x.2 + 1 else 0

/-- **Sign-graded pullback.** If every original arc has a quotient arc that is no more expensive
and has the same sign, a capped quotient potential pulls back to the original graph. -/
theorem signed_pull [DecidableLT K] (L : Nat) (π : S → Q) (C : S → S → K → Prop)
    (W : Q → Q → K → Prop)
    (sim : ∀ x y c, C x y c → ∃ w, W (π x) (π y) w ∧ w ≤ c ∧ (w < 0 ↔ c < 0))
    (q : Q × Nat → K) (hq : Pot (Capped L W) q) :
    Pot (Capped L C) fun x => q (π x.1, x.2) := by
  rintro x y c ⟨he, hx, hy, hstep⟩
  obtain ⟨w, hw, hle, hs⟩ := sim _ _ _ he
  have := hq (π x.1, x.2) (π y.1, y.2) w ⟨hw, hx, hy, by simp only [hs]; exact hstep⟩
  grind

/-- **Descent through a gauge.** `h` is any potential offset on the original vertices. If every
original arc is covered by a quotient arc of no larger adjusted cost, every quotient arc lifts
from every source without increasing the adjusted cost, and minima over fibers are attained, then
the original graph has a potential exactly when the quotient has one. -/
theorem gauge_iff (C : S → S → K → Prop) (W : Q → Q → K → Prop) (π : S → Q) (h : S → K)
    (project : ∀ x y c, C x y c → ∃ w, W (π x) (π y) w ∧ w ≤ c + h x - h y)
    (lift : ∀ x b w, W (π x) b w → ∃ y c, C x y c ∧ π y = b ∧ c + h x - h y ≤ w)
    (mins : ∀ f : S → K, ∀ a : Q, ∃ x, π x = a ∧ ∀ y, π y = a → f x ≤ f y) :
    (∃ p, Pot C p) ↔ ∃ q, Pot W q := by
  constructor
  · rintro ⟨p, hp⟩
    let f : S → K := fun x => p x - h x
    let r : Q → S := fun a => Classical.choose (mins f a)
    have hr (a : Q) : π (r a) = a ∧ ∀ y, π y = a → f (r a) ≤ f y :=
      Classical.choose_spec (mins f a)
    refine ⟨fun a => f (r a), ?_⟩
    intro a b w e
    have e' : W (π (r a)) b w := by rw [(hr a).1]; exact e
    obtain ⟨y, c, hc, hy, hw⟩ := lift _ _ _ e'
    have h₁ := (hr b).2 y hy
    have h₂ := hp _ _ _ hc
    dsimp [f] at h₁ ⊢
    grind
  · rintro ⟨q, hq⟩
    refine ⟨fun x => q (π x) + h x, ?_⟩
    intro x y c e
    obtain ⟨w, hw, hle⟩ := project x y c e
    have := hq _ _ _ hw
    grind

/-- A nonempty finite fiber attains every minimum. -/
theorem finite_fiber_min (π : S → Q)
    (fib : ∀ a, ∃ x xs, ∀ y, y ∈ (x :: xs : List S) ↔ π y = a) (f : S → K) (a : Q) :
    ∃ x, π x = a ∧ ∀ y, π y = a → f x ≤ f y := by
  have aux (x : S) (xs : List S) :
      ∃ z, z ∈ x :: xs ∧ ∀ y, y ∈ x :: xs → f z ≤ f y := by
    induction xs generalizing x with
    | nil => exact ⟨x, by simp, by simp⟩
    | cons u us ih =>
      obtain ⟨z, hz, hmin⟩ := ih u
      by_cases h : f x ≤ f z
      · refine ⟨x, by simp, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h'
        · grind
        · have := hmin y h'; grind
      · refine ⟨z, List.mem_cons_of_mem x hz, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h'
        · grind
        · exact hmin y h'
  obtain ⟨x, xs, hx⟩ := fib a
  obtain ⟨z, hz, hmin⟩ := aux x xs
  exact ⟨z, (hx z).mp hz, fun y hy => hmin y ((hx y).mpr hy)⟩

/-- **Finite-fiber descent.** With nonempty finite fibers (of any, possibly unbounded, sizes) the
quotient and the original graph have potentials simultaneously. -/
theorem finite_fiber_descent (C : S → S → K → Prop) (W : Q → Q → K → Prop) (π : S → Q)
    (h : S → K)
    (project : ∀ x y c, C x y c → ∃ w, W (π x) (π y) w ∧ w ≤ c + h x - h y)
    (lift : ∀ x b w, W (π x) b w → ∃ y c, C x y c ∧ π y = b ∧ c + h x - h y ≤ w)
    (fib : ∀ a, ∃ x xs, ∀ y, y ∈ (x :: xs : List S) ↔ π y = a) :
    (∃ p, Pot C p) ↔ ∃ q, Pot W q :=
  gauge_iff C W π h project lift (finite_fiber_min π fib)

end

/-! ### Counterexamples over the integers -/

/-- One vertex carrying loops of costs `-1` and `0`. -/
def twoLoops (_ _ : Unit) (c : Int) : Prop := c = -1 ∨ c = 0

/-- Its pairwise-minimum quotient keeps only the loop of cost `-1`. -/
def minLoop (_ _ : Unit) (c : Int) : Prop := c = -1

/-- **Pairwise minima are unsound.** For every cap `L ≥ 1` the minimum quotient has a potential,
every original arc is covered by a cheaper quotient arc, and yet the original has no potential:
the loop of cost `0` resets the counter, and the quotient forgot it. -/
theorem two_loops_defeat_minimum {L : Nat} (hL : 1 ≤ L) :
    (∀ x y c, twoLoops x y c → ∃ w, minLoop x y w ∧ w ≤ c) ∧
    (∃ p, Pot (Capped L minLoop) p) ∧ ¬ ∃ p, Pot (Capped L twoLoops) p := by
  refine ⟨?_, ⟨fun x => -(x.2 : Int), ?_⟩, ?_⟩
  · rintro x y c (rfl | rfl) <;> exact ⟨-1, rfl, by omega⟩
  · rintro x y c ⟨rfl, _, _, hstep⟩
    simp at hstep; dsimp only; omega
  · rintro ⟨p, hp⟩
    have h1 := hp ((), 0) ((), 1) (-1) ⟨.inl rfl, Nat.zero_le _, hL, by simp⟩
    have h2 := hp ((), 1) ((), 0) 0 ⟨.inr rfl, hL, Nat.zero_le _, by simp⟩
    omega

/-- The open path with arc costs `-1, 0`. -/
def openPath (x y : Fin 3) (c : Int) : Prop :=
  (x = 0 ∧ y = 1 ∧ c = -1) ∨ (x = 1 ∧ y = 2 ∧ c = 0)

/-- Sign preservation gives soundness only in one direction. Collapsing the open path to a point
keeps all signs and costs, the path has a potential at every cap, the quotient has none. -/
theorem signed_quotient_need_not_reflect {L : Nat} (hL : 1 ≤ L) :
    (∀ x y c, openPath x y c → ∃ w, twoLoops () () w ∧ w ≤ c ∧ (w < 0 ↔ c < 0)) ∧
    (∃ p, Pot (Capped L openPath) p) ∧ ¬ ∃ p, Pot (Capped L twoLoops) p := by
  refine ⟨?_, ⟨fun x => if x.1 = 0 then 1 else 0, ?_⟩, (two_loops_defeat_minimum hL).2.2⟩
  · rintro x y c (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)
    · exact ⟨-1, .inl rfl, by omega, Iff.rfl⟩
    · exact ⟨0, .inr rfl, by omega, Iff.rfl⟩
  · rintro ⟨x, i⟩ ⟨y, j⟩ c ⟨h, _⟩
    rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> dsimp only at h1 h2 ⊢ <;> subst h1 <;>
      subst h2 <;> simp

/-- The countable ray `0 → 1 → 2 → ...` with every arc of cost `-1`. -/
def rayArc (x y : Nat) (c : Int) : Prop := y = x + 1 ∧ c = -1

/-- **Infinite fibers defeat descent.** The ray covers a single loop of cost `-1`: every arc
projects, every quotient arc has exactly one lift from every source, at equal cost. The ray has a
potential, the loop does not. Only the attained minima are missing. -/
theorem ray_defeats_descent :
    (∀ x y c, rayArc x y c → ∃ w, minLoop () () w ∧ w ≤ c) ∧
    (∀ x w, minLoop () () w →
      ∃ y, rayArc x y w ∧ ∀ y' c', rayArc x y' c' → y' = y ∧ c' = w) ∧
    (∃ p, Pot rayArc p) ∧ ¬ ∃ p, Pot minLoop p := by
  refine ⟨?_, ?_, ⟨fun n => -(n : Int), ?_⟩, ?_⟩
  · rintro x y c ⟨_, rfl⟩; exact ⟨-1, rfl, by omega⟩
  · rintro x w rfl; exact ⟨x + 1, ⟨rfl, rfl⟩, fun y' c' ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  · rintro x y c ⟨rfl, rfl⟩; dsimp only; omega
  · rintro ⟨p, hp⟩; have := hp () () (-1) rfl; omega

/-- The same failure at every finite cap `L ≥ 1`, after adding a loop of cost `0` everywhere. -/
theorem capped_ray_defeats_descent {L : Nat} (hL : 1 ≤ L) :
    (∃ p, Pot (Capped L fun x y c => rayArc x y c ∨ (x = y ∧ c = 0)) p) ∧
    ¬ ∃ p, Pot (Capped L twoLoops) p := by
  refine ⟨⟨fun x => -(x.1 : Int), ?_⟩, (two_loops_defeat_minimum hL).2.2⟩
  rintro ⟨x, i⟩ ⟨y, j⟩ c ⟨h, _⟩
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> dsimp only at h1 ⊢ <;> omega

end QuotientDichotomy
