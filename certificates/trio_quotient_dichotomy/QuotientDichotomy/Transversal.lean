/-
Repairing a graph with bad cycles by deleting arcs.

Costs are negated rewards, so a rewarding cycle is a cycle of negative cost. In the capped model a
walk may take at most `L` negative arcs in a row. A closed walk is dangerous when it has negative
cost and can be repeated forever inside the cap.

* Setting the cost of selected arcs to zero is not a repair: it may leave a bad cycle in place and
  may create a new one.
* Deleting arcs is a repair exactly when the deleted identifiers meet every negative simple cycle
  of the graph with counters, equivalently every dangerous closed walk with at most
  `(L + 1) |V|` arcs.
-/
import QuotientDichotomy.Walk

namespace QuotientDichotomy

section
variable {V K : Type} [LE K] [LT K] [DecidableLT K] [Lean.Grind.IntModule K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedAdd K]

/-! ### The graph with counters -/

/-- Counter update. -/
def bump (i : Nat) (w : K) : Nat := if w < 0 then i + 1 else 0

/-- Forget the counters of an arc. The identifier is kept. -/
def proj (f : Arc (V × Nat) K) : Arc V K := ⟨f.id, f.src.1, f.cost, f.dst.1⟩

/-- Arcs with counters: every copy of an arc keeps the identifier of the original. -/
def LiftArc (L : Nat) (E : Arc V K → Prop) (f : Arc (V × Nat) K) : Prop :=
  E (proj f) ∧ f.src.2 ≤ L ∧ f.dst.2 ≤ L ∧ f.dst.2 = bump f.src.2 f.cost

/-- All copies of the arcs of a list. -/
def liftList (L : Nat) (E : List (Arc V K)) : List (Arc (V × Nat) K) :=
  E.flatMap fun e => ((List.range (L + 1)).filter fun i => decide (bump i e.cost ≤ L)).map
    fun i => ⟨e.id, (e.src, i), e.cost, (e.dst, bump i e.cost)⟩

theorem mem_liftList {L : Nat} {E : List (Arc V K)} {f : Arc (V × Nat) K} :
    f ∈ liftList L E ↔ LiftArc L (· ∈ E) f := by
  simp only [liftList, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, LiftArc]
  constructor
  · rintro ⟨e, he, i, ⟨hi, hb⟩, rfl⟩
    exact ⟨he, Nat.lt_succ_iff.mp hi, hb, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨proj f, h1, f.src.2, ⟨by omega, ?_⟩, ?_⟩
    · simp only [proj]; omega
    · obtain ⟨k, ⟨a, i⟩, w, ⟨b, j⟩⟩ := f
      simp only at h4
      subst h4
      rfl

/-- `RunOK L i es j`: starting from counter `i`, the arcs `es` never push it above `L` and leave
it at `j`. -/
def RunOK (L : Nat) : Nat → List (Arc V K) → Nat → Prop
  | i, [], j => i = j
  | i, e :: es, j => bump i e.cost ≤ L ∧ RunOK L (bump i e.cost) es j

/-- Every block of consecutive negative arcs has length at most `L`. -/
def RunsAtMost (L : Nat) (es : List (Arc V K)) : Prop :=
  ∀ p r s, es = p ++ r ++ s → (∀ e ∈ r, e.cost < 0) → r.length ≤ L

/-- `k` copies of `c`. -/
def rep {α : Type} : Nat → List α → List α
  | 0, _ => []
  | k + 1, c => c ++ rep k c

/-- A nonempty closed walk of negative cost all of whose repetitions respect the cap. -/
def Dangerous (L : Nat) (E : Arc V K → Prop) (u : V) (c : List (Arc V K)) : Prop :=
  IsWalk E u c u ∧ c ≠ [] ∧ weight c < 0 ∧ ∀ k, RunsAtMost L (rep k c)

theorem weight_proj (fs : List (Arc (V × Nat) K)) : weight (fs.map proj) = weight fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons, weight, ih]; rfl

theorem walk_of_lift {L : Nat} {E : Arc V K → Prop} {a b : V × Nat} {fs : List (Arc (V × Nat) K)}
    (h : IsWalk (LiftArc L E) a fs b) :
    IsWalk E a.1 (fs.map proj) b.1 ∧ RunOK L a.2 (fs.map proj) b.2 := by
  induction fs generalizing a with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
    subst h5
    obtain ⟨g1, g2⟩ := ih h6
    refine ⟨⟨h1, rfl, g1⟩, ?_, ?_⟩
    · show bump f.src.2 f.cost ≤ L
      omega
    · show RunOK L (bump f.src.2 f.cost) _ _
      rw [← h4]; exact g2

theorem lift_of_walk {L : Nat} {E : Arc V K → Prop} {a b : V} {i j : Nat} {es : List (Arc V K)}
    (hi : i ≤ L) (h : IsWalk E a es b) (hr : RunOK L i es j) :
    ∃ fs, IsWalk (LiftArc L E) (a, i) fs (b, j) ∧ fs.map proj = es := by
  induction es generalizing a i with
  | nil => cases h; cases hr; exact ⟨[], rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨h1, h2, h3⟩ := h
    subst h2
    obtain ⟨fs, g1, g2⟩ := ih hr.1 h3 hr.2
    refine ⟨⟨e.id, (e.src, i), e.cost, (e.dst, bump i e.cost)⟩ :: fs,
      ⟨⟨h1, hi, hr.1, rfl⟩, rfl, g1⟩, ?_⟩
    simp [g2, proj]

theorem RunOK.append {L : Nat} {p q : List (Arc V K)} {i j k : Nat} (hp : RunOK L i p j)
    (hq : RunOK L j q k) : RunOK L i (p ++ q) k := by
  induction p generalizing i with
  | nil => cases hp; exact hq
  | cons e p ih => exact ⟨hp.1, ih hp.2⟩

/-- A block of negative arcs starting at counter `i` fits only if `i` plus its length does. -/
theorem RunOK.block {L : Nat} : ∀ {r s : List (Arc V K)} {i j : Nat}, i ≤ L →
    RunOK L i (r ++ s) j → (∀ e ∈ r, e.cost < 0) → i + r.length ≤ L := by
  intro r
  induction r with
  | nil => intro s i j hi _ _; simpa using hi
  | cons e r ih =>
    intro s i j _ h hneg
    obtain ⟨h1, h2⟩ := h
    have hb : bump i e.cost = i + 1 := by simp [bump, hneg e (List.mem_cons_self ..)]
    rw [hb] at h1 h2
    have := ih h1 h2 fun x hx => hneg x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons]; omega

theorem RunOK.runs {L : Nat} {es : List (Arc V K)} : ∀ {i j : Nat}, i ≤ L → RunOK L i es j →
    RunsAtMost L es := by
  induction es with
  | nil =>
    intro i j _ _ p r s he _
    have := congrArg List.length he
    simp at this; omega
  | cons e es ih =>
    intro i j hi hr p r s he hneg
    cases p with
    | nil =>
      rw [List.nil_append] at he
      rw [he] at hr
      have := hr.block hi hneg; omega
    | cons x p =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact ih hr.1 hr.2 p r s he.2 hneg

theorem RunsAtMost.tail {L : Nat} {e : Arc V K} {es : List (Arc V K)}
    (h : RunsAtMost L (e :: es)) : RunsAtMost L es := fun p r s he hr =>
  h (e :: p) r s (by simp [he]) hr

/-- The converse: respected caps can be traced by the counter. -/
theorem runOK_of_runs {L : Nat} {es : List (Arc V K)} : ∀ {i : Nat}, i ≤ L → RunsAtMost L es →
    (∀ r s, es = r ++ s → (∀ e ∈ r, e.cost < 0) → i + r.length ≤ L) →
    ∃ j, j ≤ L ∧ RunOK L i es j := by
  induction es with
  | nil => intro i hi _ _; exact ⟨i, hi, rfl⟩
  | cons e es ih =>
    intro i hi hb hp
    by_cases hw : e.cost < 0
    · have h1 : bump i e.cost = i + 1 := by simp [bump, hw]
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
    · have h1 : bump i e.cost = 0 := by simp [bump, hw]
      obtain ⟨j, hj, hr⟩ := ih (i := 0) (Nat.zero_le _) hb.tail (by
        intro r s he hr
        have := hb [e] r s (by simp [he]) hr
        omega)
      exact ⟨j, hj, by rw [h1]; exact Nat.zero_le _, by rw [h1]; exact hr⟩

theorem RunOK.split {L : Nat} {p q : List (Arc V K)} {i k : Nat} (h : RunOK L i (p ++ q) k) :
    ∃ j, RunOK L i p j ∧ RunOK L j q k := by
  induction p generalizing i with
  | nil => exact ⟨i, rfl, h⟩
  | cons e p ih =>
    obtain ⟨j, h1, h2⟩ := ih h.2
    exact ⟨j, ⟨h.1, h1⟩, h2⟩

/-- After a nonnegative arc the final counter no longer depends on the initial one. -/
theorem RunOK.end_unique {L : Nat} {es : List (Arc V K)} (hx : ∃ e ∈ es, ¬ e.cost < 0) :
    ∀ {i i' j j' : Nat}, RunOK L i es j → RunOK L i' es j' → j = j' := by
  have det : ∀ (es : List (Arc V K)) {i j j' : Nat}, RunOK L i es j → RunOK L i es j' →
      j = j' := by
    intro es
    induction es with
    | nil => intro i j j' h h'; cases h; cases h'; rfl
    | cons e es ih => intro i j j' h h'; exact ih h.2 h'.2
  induction es with
  | nil => obtain ⟨e, he, _⟩ := hx; cases he
  | cons e es ih =>
    intro i i' j j' h h'
    by_cases hw : e.cost < 0
    · refine ih ?_ h.2 h'.2
      obtain ⟨x, hx, hxw⟩ := hx
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx] at hxw; exact absurd hw hxw
      · exact ⟨x, hx, hxw⟩
    · have h1 := h.2
      have h2 := h'.2
      rw [show bump i e.cost = 0 by simp [bump, hw]] at h1
      rw [show bump i' e.cost = 0 by simp [bump, hw]] at h2
      exact det es h1 h2

/-- A walk that can be repeated forever inside a finite cap contains a nonnegative arc. -/
theorem exists_reset {L : Nat} {c : List (Arc V K)} (hne : c ≠ [])
    (hb : ∀ k, RunsAtMost L (rep k c)) : ∃ e ∈ c, ¬ e.cost < 0 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ e ∈ c, e.cost < 0 := fun e he =>
    Classical.byContradiction fun h => hno ⟨e, he, h⟩
  have hk : ∀ k, (∀ e ∈ rep k c, e.cost < 0) ∧ k ≤ (rep k c).length := by
    intro k
    induction k with
    | zero => exact ⟨fun e he => (by cases he), Nat.zero_le _⟩
    | succ k ih =>
      have : 0 < c.length := List.length_pos_iff.mpr hne
      refine ⟨fun e he => ?_, by simp only [rep, List.length_append]; omega⟩
      rcases List.mem_append.mp he with he | he
      · exact hall e he
      · exact ih.1 e he
  have h1 := hb (L + 1) [] (rep (L + 1) c) [] (by simp) (hk _).1
  have h2 := (hk (L + 1)).2
  omega

/-- A negative closed walk with counters projects to a dangerous closed walk. -/
theorem dangerous_of_lift {L : Nat} {E : Arc V K → Prop} {x : V × Nat}
    {fs : List (Arc (V × Nat) K)} (h : IsWalk (LiftArc L E) x fs x) (hne : fs ≠ [])
    (hw : weight fs < 0) : Dangerous L E x.1 (fs.map proj) := by
  obtain ⟨h1, h2⟩ := walk_of_lift h
  have hi : x.2 ≤ L := by
    cases fs with
    | nil => exact absurd rfl hne
    | cons f fs => rw [← h.2.1]; exact h.1.2.1
  refine ⟨h1, by simpa using hne, by rw [weight_proj]; exact hw, fun k => ?_⟩
  have : RunOK L x.2 (rep k (fs.map proj)) x.2 := by
    induction k with
    | zero => rfl
    | succ k ih => exact h2.append ih
  exact this.runs hi

/-- Conversely a dangerous closed walk closes up once counters are added. -/
theorem lift_of_dangerous {L : Nat} {E : Arc V K → Prop} {u : V} {c : List (Arc V K)}
    (h : Dangerous L E u c) :
    ∃ i fs, IsWalk (LiftArc L E) (u, i) fs (u, i) ∧ fs.map proj = c := by
  obtain ⟨h1, h2, _, h4⟩ := h
  have hb := h4 2
  obtain ⟨k, hk, hr⟩ := runOK_of_runs (Nat.zero_le L) hb (by
    intro r s he hr
    have := hb [] r s (by simpa using he) hr
    omega)
  obtain ⟨j, r1, r2⟩ := RunOK.split (p := c) (q := c ++ []) hr
  rw [List.append_nil] at r2
  have hjk : j = k := RunOK.end_unique (exists_reset h2 h4) r1 r2
  subst hjk
  obtain ⟨fs, g1, g2⟩ := lift_of_walk hk h1 r2
  exact ⟨j, fs, g1, g2⟩

/-! ### Deletion -/

/-- The arcs whose identifier is not deleted. -/
def surviving (D : Nat → Bool) (E : List (Arc V K)) : List (Arc V K) := E.filter fun e => !D e.id

theorem mem_surviving {D : Nat → Bool} {E : List (Arc V K)} {e : Arc V K} :
    e ∈ surviving D E ↔ e ∈ E ∧ D e.id = false := by
  simp [surviving, List.mem_filter]

/-- A list of deleted identifiers hits a cycle when some arc of the cycle is deleted. -/
def Hits {W : Type} (D : Nat → Bool) (c : List (Arc W K)) : Prop := ∃ e ∈ c, D e.id = true

theorem not_hits {W : Type} {D : Nat → Bool} {c : List (Arc W K)} (h : ¬ Hits D c) :
    ∀ e ∈ c, D e.id = false := fun e he => by
  cases hD : D e.id
  · rfl
  · exact absurd ⟨e, he, hD⟩ h

/-- **Deletion without a cap.** Deleting `D` leaves a graph with a potential exactly when `D`
meets every simple cycle of negative cost. -/
theorem deletion_iff_hits_simple (D : Nat → Bool) (E : List (Arc V K)) :
    (∃ φ, IsPotential (· ∈ surviving D E) φ) ↔
      ∀ x c, SimpleCycle (· ∈ E) x c → weight c < 0 → Hits D c := by
  rw [potential_iff_simple]
  constructor
  · intro h x c hc hw
    apply Classical.byContradiction
    intro hn
    have := h x c ⟨hc.1.mono fun e he => mem_surviving.mpr ⟨hc.1.mem e he, not_hits hn e he⟩,
      hc.2⟩
    grind
  · intro h x c hc
    apply Classical.byContradiction
    intro hw
    have hsub := hc.1.mem
    obtain ⟨e, he, hD⟩ := h x c ⟨hc.1.mono fun e he => (mem_surviving.mp (hsub e he)).1, hc.2⟩
      (by grind)
    have := (mem_surviving.mp (hsub e he)).2
    rw [hD] at this; cases this

theorem lift_surviving {L : Nat} {D : Nat → Bool} {E : List (Arc V K)} {f : Arc (V × Nat) K} :
    LiftArc L (· ∈ surviving D E) f ↔ LiftArc L (· ∈ E) f ∧ D f.id = false := by
  show (proj f ∈ surviving D E ∧ _) ↔ (proj f ∈ E ∧ _) ∧ _
  rw [mem_surviving]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- **Deletion under a cap.** Fix a cap `L`, a finite arc list `E` with all sources in `vs`, and a
set `D` of deleted identifiers. The following are equivalent:
1. the surviving arcs admit a potential on the graph with counters,
2. `D` meets every simple negative cycle of the original graph with counters,
3. `D` meets every dangerous closed walk with at most `(L + 1) |vs|` arcs,
4. `D` meets every dangerous closed walk. -/
theorem capped_deletion (L : Nat) (D : Nat → Bool) (E : List (Arc V K)) (vs : List V)
    (hvs : ∀ e ∈ E, e.src ∈ vs) :
    ((∃ φ, IsPotential (LiftArc L (· ∈ surviving D E)) φ) ↔
      ∀ x c, SimpleCycle (LiftArc L (· ∈ E)) x c → weight c < 0 → Hits D c) ∧
    ((∃ φ, IsPotential (LiftArc L (· ∈ surviving D E)) φ) ↔
      ∀ u c, Dangerous L (· ∈ E) u c → c.length ≤ (L + 1) * vs.length → Hits D c) ∧
    ((∃ φ, IsPotential (LiftArc L (· ∈ surviving D E)) φ) ↔
      ∀ u c, Dangerous L (· ∈ E) u c → Hits D c) := by
  have h14 : (∃ φ, IsPotential (LiftArc L (· ∈ surviving D E)) φ) →
      ∀ u c, Dangerous L (· ∈ E) u c → Hits D c := by
    rintro ⟨φ, hφ⟩ u c h
    apply Classical.byContradiction
    intro hn
    have h' : Dangerous L (· ∈ surviving D E) u c :=
      ⟨h.1.mono fun e he => mem_surviving.mpr ⟨h.1.mem e he, not_hits hn e he⟩, h.2⟩
    obtain ⟨i, fs, h1, h2⟩ := lift_of_dangerous h'
    have h3 := hφ.closed h1
    have h4 := h.2.2.1
    rw [← h2, weight_proj] at h4
    grind
  have h32 : (∀ u c, Dangerous L (· ∈ E) u c → c.length ≤ (L + 1) * vs.length → Hits D c) →
      ∀ x c, SimpleCycle (LiftArc L (· ∈ E)) x c → weight c < 0 → Hits D c := by
    intro h x c hc hw
    have hlen : c.length ≤ (L + 1) * vs.length := by
      let lv : List (V × Nat) := vs.flatMap fun v => (List.range (L + 1)).map fun i => (v, i)
      have hl : lv.length = (L + 1) * vs.length := by
        have : ∀ ws : List V, (ws.flatMap fun v => (List.range (L + 1)).map fun i =>
            (v, i)).length = (L + 1) * ws.length := by
          intro ws
          induction ws with
          | nil => simp
          | cons v ws ih =>
            rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
            simp; omega
        exact this vs
      rw [← hl]
      refine length_le_of_nodup hc.2.2 fun e he => ?_
      obtain ⟨g1, g2, _⟩ := hc.1.mem e he
      simp only [lv, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨e.src.1, hvs _ g1, e.src.2, by omega, rfl⟩
    obtain ⟨e, he, hD⟩ := h x.1 (c.map proj) (dangerous_of_lift hc.1 hc.2.1 hw) (by simpa using hlen)
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact ⟨f, hf, hD⟩
  have h21 : (∀ x c, SimpleCycle (LiftArc L (· ∈ E)) x c → weight c < 0 → Hits D c) →
      ∃ φ, IsPotential (LiftArc L (· ∈ surviving D E)) φ := by
    intro h
    obtain ⟨φ, hφ⟩ := (potential_iff_simple (liftList L (surviving D E))).mpr (by
      intro x c hc
      apply Classical.byContradiction
      intro hw
      have hs := fun e he => lift_surviving.mp (mem_liftList.mp (hc.1.mem e he))
      obtain ⟨e, he, hD⟩ := h x c ⟨hc.1.mono fun e he => (hs e he).1, hc.2⟩ (by grind)
      have := (hs e he).2
      rw [hD] at this; cases this)
    exact ⟨φ, fun e he => hφ e (mem_liftList.mpr he)⟩
  exact ⟨⟨fun h => h32 fun u c hc _ => h14 h u c hc, h21⟩,
    ⟨fun h u c hc _ => h14 h u c hc, fun h => h21 (h32 h)⟩,
    ⟨h14, fun h => h21 (h32 fun u c hc _ => h u c hc)⟩⟩

/-! ### Zeroing -/

/-- Set the cost of the selected arcs to zero. -/
def zeroed (D : Nat → Bool) (E : List (Arc V K)) : List (Arc V K) :=
  E.map fun e => if D e.id then { e with cost := 0 } else e

/-- **What zeroing achieves.** The zeroed graph has a potential exactly when every simple cycle of
the zeroed graph is nonnegative. The costs that count are the ones left after zeroing, on all
cycles, not only on those that were negative before. -/
theorem zeroing_iff (D : Nat → Bool) (E : List (Arc V K)) :
    (∃ φ, IsPotential (· ∈ zeroed D E) φ) ↔
      ∀ x c, SimpleCycle (· ∈ zeroed D E) x c → 0 ≤ weight c := potential_iff_simple _

end

/-! ### Counterexamples over the integers -/

/-- Two vertices joined by arc 0 (cost `s`) forward and arc 1 (cost `t`) back. -/
def twoCycle (s t : Int) : List (Arc Bool Int) := [⟨0, false, s, true⟩, ⟨1, true, t, false⟩]

/-- Select arc 0. -/
def onlyZero (n : Nat) : Bool := n == 0

/-- **Zeroing can leave a bad cycle.** With costs `-1, -1` arc 0 lies on every negative simple
cycle and deleting it is a repair, but zeroing it leaves total cost `-1`. -/
theorem zeroing_leaves_bad_cycle :
    (¬ ∃ φ, IsPotential (· ∈ twoCycle (-1) (-1)) φ) ∧
    (∀ x c, SimpleCycle (· ∈ twoCycle (-1) (-1)) x c → weight c < 0 → Hits onlyZero c) ∧
    (∃ φ, IsPotential (· ∈ surviving onlyZero (twoCycle (-1) (-1))) φ) ∧
    ¬ ∃ φ, IsPotential (· ∈ zeroed onlyZero (twoCycle (-1) (-1))) φ := by
  have hdel : ∃ φ, IsPotential (· ∈ surviving onlyZero (twoCycle (-1) (-1))) φ := by
    refine ⟨fun b => if b then 1 else 0, ?_⟩
    intro e he
    simp [surviving, twoCycle, onlyZero] at he
    subst he; decide
  refine ⟨?_, (deletion_iff_hits_simple _ _).mp hdel, hdel, ?_⟩
  · rintro ⟨φ, h⟩
    have h1 := h ⟨0, false, -1, true⟩ (by simp [twoCycle])
    have h2 := h ⟨1, true, -1, false⟩ (by simp [twoCycle])
    dsimp only at h1 h2; omega
  · rintro ⟨φ, h⟩
    have h1 := h ⟨0, false, 0, true⟩ (by simp [twoCycle, zeroed, onlyZero])
    have h2 := h ⟨1, true, -1, false⟩ (by simp [twoCycle, zeroed, onlyZero])
    dsimp only at h1 h2; omega

/-- **Zeroing can create a bad cycle.** With costs `2, -1` there is a potential. After zeroing
arc 0 there is none. -/
theorem zeroing_creates_bad_cycle :
    (∃ φ, IsPotential (· ∈ twoCycle 2 (-1)) φ) ∧
    ¬ ∃ φ, IsPotential (· ∈ zeroed onlyZero (twoCycle 2 (-1))) φ := by
  refine ⟨⟨fun b => if b then 1 else 0, ?_⟩, ?_⟩
  · intro e he
    simp only [twoCycle, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  · rintro ⟨φ, h⟩
    have h1 := h ⟨0, false, 0, true⟩ (by simp [twoCycle, zeroed, onlyZero])
    have h2 := h ⟨1, true, -1, false⟩ (by simp [twoCycle, zeroed, onlyZero])
    dsimp only at h1 h2; omega

/-- One vertex with two loops, identifiers 0 and 1, of costs `s` and `t`. -/
def bouquet (s t : Int) : List (Arc Unit Int) := [⟨0, (), s, ()⟩, ⟨1, (), t, ()⟩]

/-- **Zeroing under a cap.** Two loops of cost `-1` never reset the counter, so at every cap a
potential exists. Zeroing one of them turns it into a reset and creates a dangerous cycle. -/
theorem capped_zeroing_creates {L : Nat} (hL : 1 ≤ L) :
    (∃ φ, IsPotential (LiftArc L (· ∈ bouquet (-1) (-1))) φ) ∧
    ¬ ∃ φ, IsPotential (LiftArc L (· ∈ zeroed onlyZero (bouquet (-1) (-1)))) φ := by
  refine ⟨⟨fun x => -(x.2 : Int), ?_⟩, ?_⟩
  · rintro ⟨n, ⟨u, i⟩, c, ⟨v, j⟩⟩ ⟨h, _, _, hb⟩
    have hc : c = -1 := by simp [bouquet, proj] at h; omega
    subst hc
    simp [bump] at hb; dsimp only; omega
  · rintro ⟨φ, h⟩
    have h1 := h ⟨1, ((), 0), -1, ((), 1)⟩
      ⟨by simp [bouquet, zeroed, onlyZero, proj], Nat.zero_le _, hL, by simp [bump]⟩
    have h2 := h ⟨0, ((), 1), 0, ((), 0)⟩
      ⟨by simp [bouquet, zeroed, onlyZero, proj], hL, Nat.zero_le _, by simp [bump]⟩
    dsimp only at h1 h2; omega

/-- **Simple cycles of the base graph are the wrong test.** With loops of cost `-1` and `0` no
simple cycle of the base graph is dangerous, yet at every cap `L ≥ 1` there is no potential. The
simple cycle that matters lives in the graph with counters. -/
theorem base_simple_cycles_miss {L : Nat} (hL : 1 ≤ L) :
    (∀ u c, SimpleCycle (· ∈ bouquet (-1) 0) u c → ¬ Dangerous L (· ∈ bouquet (-1) 0) u c) ∧
    ¬ ∃ φ, IsPotential (LiftArc L (· ∈ bouquet (-1) 0)) φ := by
  constructor
  · rintro u c ⟨h1, h2, h3⟩ h
    obtain ⟨e, he, hr⟩ := exists_reset h.2.1 h.2.2.2
    -- a simple cycle on one vertex is a single loop
    match c, h2 with
    | [a], _ =>
      have : a = e := (List.mem_singleton.mp he).symm
      subst this
      have := h.2.2.1
      simp only [weight] at this
      omega
    | a :: b :: l, _ => simp at h3
  · rintro ⟨φ, h⟩
    have h1 := h ⟨0, ((), 0), -1, ((), 1)⟩
      ⟨by simp [bouquet, proj], Nat.zero_le _, hL, by simp [bump]⟩
    have h2 := h ⟨1, ((), 1), 0, ((), 0)⟩
      ⟨by simp [bouquet, proj], hL, Nat.zero_le _, by simp [bump]⟩
    dsimp only at h1 h2; omega

/-- In the other direction a lone loop of cost `-1` is a negative simple cycle of the base graph
that is harmless at every finite cap. -/
theorem lone_loop_harmless (L : Nat) :
    (¬ ∃ φ, IsPotential (· ∈ [(⟨0, (), -1, ()⟩ : Arc Unit Int)]) φ) ∧
    ∃ φ, IsPotential (LiftArc L (· ∈ [(⟨0, (), -1, ()⟩ : Arc Unit Int)])) φ := by
  constructor
  · rintro ⟨φ, h⟩
    have := h _ (List.mem_singleton.mpr rfl)
    dsimp only at this; omega
  · refine ⟨fun x => -(x.2 : Int), ?_⟩
    rintro ⟨n, ⟨u, i⟩, c, ⟨v, j⟩⟩ ⟨h, _, _, hb⟩
    have hc : c = -1 := by simp [proj] at h; omega
    subst hc
    simp [bump] at hb; dsimp only; omega

end QuotientDichotomy
