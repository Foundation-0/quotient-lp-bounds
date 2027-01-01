import DeficitCredit.Automaton

/-!
# Potentials and loops are dual

A potential proves a ratio. A loop with positive reduced cost refutes it. For a controller with
finitely many reachable states exactly one of the two exists. A potential on a quotient lifts to
any system that maps onto it.
-/

namespace DeficitCredit

open Machine

/-- A nonempty set of integers with an upper bound has a largest element. -/
theorem exists_greatest_int {p : Int → Prop} {K : Int} (hb : ∀ z, p z → z ≤ K) (z : Int)
    (hz : p z) : ∃ m, p m ∧ ∀ y, p y → y ≤ m := by
  generalize hn : (K - z).toNat = n
  induction n using Nat.strongRecOn generalizing z with
  | _ n ih =>
    by_cases h : ∃ y, p y ∧ z < y
    · obtain ⟨y, hy, hlt⟩ := h
      have := hb y hy
      exact ih (K - y).toNat (by omega) y hy rfl
    · exact ⟨z, hz, fun y hy => Int.not_lt.1 fun hlt => h ⟨y, hy, hlt⟩⟩

namespace Machine

variable {σ : Type u} (M : Machine σ)

def Reachable (s : σ) : Prop := ∃ u, M.run M.start u = s

/-- Every loop through a reachable state has reduced cost at most `0`. -/
def NoPositiveLoop (q : Nat) (lam : Rat) : Prop :=
  ∀ s c, M.Reachable s → M.run s c = s → M.reduced q lam s c ≤ 0

/-- Times the denominator of `lam`, a reduced cost is an integer. -/
theorem reduced_scaled (q : Nat) (lam : Rat) (s : σ) (w : List Nat) :
    ((lam.den * M.ticks q s w - (lam.den * q + lam.num) * M.progress s w : Int) : Rat) =
      lam.den * M.reduced q lam s w := by
  have h1 : lam * lam.den = lam.num := by
    have h2 : (lam.den : Rat) ≠ 0 := by
      have := Rat.natCast_lt_natCast.2 lam.den_pos
      grind
    have h3 := Rat.divInt_eq_div lam.num lam.den
    rw [Rat.num_divInt_den, Rat.intCast_natCast] at h3
    exact (congrArg (· * (lam.den : Rat)) h3).trans (Rat.div_mul_cancel h2)
  simp only [reduced, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_natCast]
  grind

/-- A bound for all words from the start yields a potential on the reachable states. No
finiteness is needed. -/
theorem exists_potential_of_bound {q : Nat} {lam C : Rat}
    (h : ∀ w, M.reduced q lam M.start w ≤ C) : ∃ phi, M.Potential q lam M.Reachable phi := by
  have hd : (0 : Rat) < lam.den := by exact_mod_cast lam.den_pos
  have key : ∀ s, M.Reachable s → ∃ x : Rat,
      (∃ u, M.run M.start u = s ∧ M.reduced q lam M.start u = x) ∧
      ∀ u, M.run M.start u = s → M.reduced q lam M.start u ≤ x := by
    rintro s ⟨u, hu⟩
    obtain ⟨m, ⟨v, hv, hm⟩, hmax⟩ := exists_greatest_int
      (p := fun z => ∃ v, M.run M.start v = s ∧
        lam.den * M.ticks q M.start v - (lam.den * q + lam.num) * M.progress M.start v = z)
      (K := (lam.den * C).ceil)
      (by
        rintro z ⟨v, -, rfl⟩
        have h1 := Rat.mul_le_mul_of_nonneg_left (h v) (Rat.le_of_lt hd)
        rw [← reduced_scaled] at h1
        exact Rat.intCast_le_intCast.1 (Rat.le_trans h1 Rat.le_ceil))
      _ ⟨u, hu, rfl⟩
    refine ⟨_, ⟨v, hv, rfl⟩, fun w hw => ?_⟩
    have h1 := Rat.intCast_le_intCast.2 (hm ▸ hmax _ ⟨w, hw, rfl⟩)
    rw [reduced_scaled, reduced_scaled] at h1
    exact Rat.le_of_mul_le_mul_left h1 hd
  classical
  refine ⟨fun s => if hs : M.Reachable s then Classical.choose (key s hs) else 0, ?_, ?_⟩
  · rintro s a ⟨u, rfl⟩
    exact ⟨u ++ [a], by rw [run_append]; rfl⟩
  · intro s a hs
    have hs' : M.Reachable (M.next s a) := by
      obtain ⟨u, rfl⟩ := hs
      exact ⟨u ++ [a], by rw [run_append]; rfl⟩
    simp only [hs, hs', dite_true]
    obtain ⟨⟨u, hu, hx⟩, -⟩ := Classical.choose_spec (key s hs)
    have h2 := (Classical.choose_spec (key _ hs')).2 (u ++ [a]) (by rw [run_append, hu]; rfl)
    rw [reduced_append, hx, hu, reduced_cons, reduced_nil] at h2
    grind

theorem stepReduced_bounded (q : Nat) (lam : Rat) (S : List σ) :
    ∃ K : Rat, 0 ≤ K ∧ ∀ s ∈ S, ∀ a, M.stepReduced q lam s a ≤ K := by
  have one : ∀ s, ∃ K : Rat, ∀ a, M.stepReduced q lam s a ≤ K := by
    intro s
    have hg : ∃ g : Nat, ∀ a, (M.mode s).gain a ≤ g := by
      cases M.mode s with
      | safe => exact ⟨1, fun _ => Nat.le_refl _⟩
      | fast o k => exact ⟨k + 1, fun a => by simp only [Mode.gain]; omega⟩
    obtain ⟨g, hg⟩ := hg
    refine ⟨((q + (M.mode s).over : Nat) : Rat) + max 0 (-(q + lam)) * g, fun a => ?_⟩
    have h1 := Rat.natCast_le_natCast.2 (hg a)
    have h0 : (0 : Rat) ≤ (M.mode s).gain a := Rat.natCast_nonneg
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (c := max 0 (-(q + lam))) (by grind)
    have h3 := Rat.mul_le_mul_of_nonneg_right (a := -(q + lam)) (b := max 0 (-(q + lam)))
      (by grind) h0
    unfold stepReduced
    grind
  induction S with
  | nil => exact ⟨0, Rat.le_refl, fun s hs => absurd hs (by simp)⟩
  | cons s S ih =>
    obtain ⟨K, h0, hK⟩ := ih
    obtain ⟨K', hK'⟩ := one s
    refine ⟨max K K', by grind, fun t ht a => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · have := hK' a; grind
    · have := hK t ht a; grind

/-- A long walk repeats a state. -/
theorem exists_repeat (S : List σ) (s : σ) (w : List Nat) (hS : ∀ u v, w = u ++ v →
    M.run s u ∈ S) (hl : S.length ≤ w.length) :
    ∃ x y z, w = x ++ y ++ z ∧ y ≠ [] ∧ M.run (M.run s x) y = M.run s x := by
  classical
  apply Classical.byContradiction
  intro hn
  have hnd : ((List.range (w.length + 1)).map fun i => M.run s (w.take i)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j hi hj hij heq
    rw [List.mem_range] at hi hj
    have h1 : w.take j = w.take i ++ (w.drop i).take (j - i) := by
      rw [← List.take_add]; congr 1; omega
    refine hn ⟨w.take i, (w.drop i).take (j - i), w.drop j, ?_, ?_, ?_⟩
    · rw [← h1, List.take_append_drop]
    · intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_drop, List.length_nil] at this
      omega
    · rw [← run_append, ← h1]; exact heq.symm
  have := hnd.length_le_of_subset (l₂ := S) (by
    intro t ht
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
    exact hS _ (w.drop i) (List.take_append_drop i w).symm)
  simp only [List.length_map, List.length_range] at this
  omega

/-- With finitely many reachable states and no positive loop, reduced costs are bounded. -/
theorem bound_of_noPositiveLoop {q : Nat} {lam : Rat} (S : List σ)
    (hS : ∀ s, M.Reachable s → s ∈ S) (h : M.NoPositiveLoop q lam) :
    ∃ C : Rat, ∀ w, M.reduced q lam M.start w ≤ C := by
  obtain ⟨K, h0, hK⟩ := M.stepReduced_bounded q lam S
  have short : ∀ w s, M.Reachable s → M.reduced q lam s w ≤ w.length * K := by
    intro w
    induction w with
    | nil => intro s _; simp
    | cons a w ih =>
      intro s hs
      have h1 := hK s (hS s hs) a
      have h2 := ih (M.next s a) (by
        obtain ⟨u, rfl⟩ := hs
        exact ⟨u ++ [a], by rw [run_append]; rfl⟩)
      rw [reduced_cons, List.length_cons, Rat.natCast_add]
      grind
  refine ⟨S.length * K, fun w => ?_⟩
  generalize hn : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n ih =>
    by_cases hl : S.length ≤ w.length
    · obtain ⟨x, y, z, rfl, hy, hxy⟩ := M.exists_repeat S M.start w
        (fun u _ _ => hS _ ⟨u, rfl⟩) hl
      have hy' := List.length_pos_iff.2 hy
      have h1 := ih (x ++ z).length (by
        simp only [List.length_append] at hn ⊢; omega) (x ++ z) rfl
      have h2 := h _ y ⟨x, rfl⟩ hxy
      rw [reduced_append] at h1
      rw [reduced_append, reduced_append, run_append, hxy]
      grind
    · have h1 := short w M.start ⟨[], rfl⟩
      have h2 := Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.2 (Nat.le_of_not_le hl)) h0
      grind

/-- Exact duality. With finitely many reachable states, three statements agree: the ratio is
guaranteed, a potential exists, and no reachable loop has positive reduced cost. -/
theorem duality {q : Nat} (hq : 0 < q) (lam : Rat) (S : List σ)
    (hS : ∀ s, M.Reachable s → s ∈ S) :
    (M.Guarantees q (1 + lam / q) ↔ M.NoPositiveLoop q lam) ∧
    ((∃ phi, M.Potential q lam M.Reachable phi) ↔ M.NoPositiveLoop q lam) := by
  have h1 : M.Guarantees q (1 + lam / q) → M.NoPositiveLoop q lam :=
    fun h _ _ ⟨u, hu⟩ hc => loop_nonpos M hq h u hu hc
  have h2 : (∃ phi, M.Potential q lam M.Reachable phi) → M.NoPositiveLoop q lam := by
    rintro ⟨phi, h⟩ s c hs hc
    have := h.reduced_le hs c
    rw [hc] at this
    grind
  exact ⟨⟨h1, fun h => (M.guarantees_iff hq lam).2 (M.bound_of_noPositiveLoop S hS h)⟩,
    ⟨h2, fun h => M.exists_potential_of_bound (M.bound_of_noPositiveLoop S hS h).choose_spec⟩⟩

/-! ## Quotients -/

/-- `pi` maps a concrete system onto a quotient: it respects start, mode and steps. -/
structure Quotient {τ : Type v} (N : Machine τ) (M : Machine σ) (pi : τ → σ) : Prop where
  start : pi N.start = M.start
  mode : ∀ t, N.mode t = M.mode (pi t)
  next : ∀ t a, pi (N.next t a) = M.next (pi t) a

variable {M}

/-- A potential on the quotient, read through `pi`, is a potential on the concrete system. -/
theorem Potential.lift {τ : Type v} {N : Machine τ} {pi : τ → σ} (hp : Quotient N M pi)
    {q : Nat} {lam : Rat} {Inv : σ → Prop} {phi : σ → Rat} (h : M.Potential q lam Inv phi) :
    N.Potential q lam (fun t => Inv (pi t)) (fun t => phi (pi t)) := by
  refine ⟨fun t a ht => ?_, fun t a ht => ?_⟩
  · rw [hp.next]; exact h.closed _ a ht
  · rw [hp.next, stepReduced, hp.mode]; exact h.step _ a ht

variable (M) in
/-- The concrete system whose states are full histories. -/
def histories : Machine (List Nat) where
  start := []
  mode u := M.mode (M.run M.start u)
  next u a := u ++ [a]

variable (M) in
/-- Every controller is a quotient of its history tree. -/
theorem histories_quotient : Quotient M.histories M (M.run M.start) :=
  ⟨rfl, fun _ => rfl, fun u a => by simp only [histories, run_append]; rfl⟩

/-- Edge length of a step at ratio `1 + lam / q`, in ticks. -/
def edgeLength (M : Machine σ) (q : Nat) (lam : Rat) (s : σ) (a : Nat) : Rat :=
  -M.stepReduced q lam s a

/-- The form of `PROOF.md` section 1: `h = phi` satisfies `h u - h v <= length` on every edge of
the quotient, and the bound lifts to every edge of the concrete system. -/
theorem lipschitz_lift {τ : Type v} {N : Machine τ} {pi : τ → σ} (hp : Quotient N M pi)
    {q : Nat} {lam : Rat} {Inv : σ → Prop} {phi : σ → Rat} (h : M.Potential q lam Inv phi)
    (t : τ) (a : Nat) (ht : Inv (pi t)) :
    phi (pi t) - phi (pi (N.next t a)) ≤ N.edgeLength q lam t a := by
  have := (h.lift hp).step t a ht
  rw [edgeLength]
  grind

end Machine

/-! ## The deficit counter -/

variable {W : Weights} {D R : Nat}

/-- All valid states. -/
def states (D R : Nat) : List St :=
  (List.range D).map .active ++ (List.range R).map .cool ++ [.probe]

theorem mem_states (s : St) : s ∈ states D R ↔ Valid D R s := by
  cases s <;> simp [states, Valid]

/-- A matched pair for the deficit counter with entry `D - 1`, at rate `peak`. The function `phi`
is a potential, and some reachable loop with positive progress has reduced cost exactly `0`. The
upper and lower bounds therefore meet with no gap. -/
theorem deficit_primal_dual (hF : 0 < W.fast) (hB : 1 ≤ W.probeWidth) (hD : 1 ≤ D)
    (hR : 1 ≤ R) :
    (deficit W D R (D - 1)).Potential W.q (peak W R) (Valid D R) (phi W D R (peak W R)) ∧
    ∃ c, (deficit W D R (D - 1)).Reachable (.cool 0) ∧
      (deficit W D R (D - 1)).run (.cool 0) c = .cool 0 ∧
      0 < (deficit W D R (D - 1)).progress (.cool 0) c ∧
      (deficit W D R (D - 1)).reduced W.q (peak W R) (.cool 0) c = 0 := by
  have he : ((D - 1 : Nat) : Rat) + 1 = D := by
    have : D - 1 + 1 = D := by omega
    exact_mod_cast congrArg (Nat.cast (R := Rat)) this
  have hR' : (0 : Rat) ≤ R := Rat.natCast_nonneg
  obtain ⟨h1, h2⟩ := (peak_le_iff W R _).1 Rat.le_refl
  refine ⟨deficit_potential hR (by omega) (peak_nonneg W R) h1 (by grind), ?_⟩
  have hpos : ∀ (s : St) (a : Nat) (w : List Nat),
      0 < (deficit W D R (D - 1)).progress s (a :: w) := by
    intro s a w
    simp only [progress]
    cases (deficit W D R (D - 1)).mode s <;> simp only [Mode.gain] <;> omega
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
  by_cases h : ((W.probe : Rat) + W.fast - W.q) / ((r + 1 : Nat) + 3) ≤
      (W.probe : Rat) / ((r + 1 : Nat) + 1)
  · have hp : peak W (r + 1) = (W.probe : Rat) / ((r + 1 : Nat) + 1) := by
      unfold peak; grind
    obtain ⟨p1, p2⟩ := probeLoop_eq (W := W) (D := D) (e := D - 1) (lam := peak W (r + 1)) hR
    refine ⟨probeLoop (r + 1), ⟨_, reaches_cool hF hD⟩, p1, ?_, ?_⟩
    · simp only [probeLoop, List.replicate_succ, List.cons_append]; exact hpos _ _ _
    · rw [p2, hp, Rat.div_mul_cancel (by grind)]; grind
  · have hp : peak W (r + 1) = ((W.probe : Rat) + W.fast - W.q) / ((r + 1 : Nat) + 3) := by
      unfold peak; grind
    obtain ⟨p1, p2⟩ := reentryLoop_eq (W := W) (D := D) (e := D - 1) (lam := peak W (r + 1)) hR hB 0
      (by omega) (by omega)
    refine ⟨reentryLoop (r + 1) (0 + 1), ⟨_, reaches_cool hF hD⟩, p1, ?_, ?_⟩
    · simp only [reentryLoop, List.replicate_succ, List.cons_append]; exact hpos _ _ _
    · have h3 : ((W.probe : Rat) + W.fast - W.q) / ((r + 1 : Nat) + 3) * ((r + 1 : Nat) + 3) =
          (W.probe : Rat) + W.fast - W.q := Rat.div_mul_cancel (by grind)
      rw [p2, hp]
      grind

/-- An explicit worst input. After a run of zero outcomes, repeating one fixed loop costs exactly
`1 + peak / q` per unit of progress on every repetition. -/
theorem deficit_worst_word (hq : 0 < W.q) (hF : 0 < W.fast) (hB : 1 ≤ W.probeWidth)
    (hD : 1 ≤ D) (hR : 1 ≤ R) :
    ∃ u c, (deficit W D R (D - 1)).run (deficit W D R (D - 1)).start u = .cool 0 ∧
      0 < (deficit W D R (D - 1)).progress (.cool 0) c ∧
      ∀ n, (deficit W D R (D - 1)).cost W.q (.cool 0) (pow c n) =
        (1 + peak W R / W.q) * (deficit W D R (D - 1)).progress (.cool 0) (pow c n) := by
  obtain ⟨-, c, ⟨u, hu⟩, hc, hp, h0⟩ := deficit_primal_dual (W := W) hF hB hD hR
  exact ⟨u, c, hu, hp, fun n => cost_eq_of_reduced_zero _ hq
    ((reduced_pow _ _ _ hc n).trans (by rw [h0, Rat.mul_zero]))⟩

/-- Duality for the deficit counter with any entry deficit: a ratio is guaranteed exactly when no
reachable loop has positive reduced cost. -/
theorem deficit_guarantees_iff_noPositiveLoop {e : Nat} (hq : 0 < W.q) (hR : 1 ≤ R) (he : e < D)
    (lam : Rat) : (deficit W D R e).Guarantees W.q (1 + lam / W.q) ↔
      (deficit W D R e).NoPositiveLoop W.q lam := by
  refine ((deficit W D R e).duality hq lam (states D R) ?_).1
  rintro s ⟨u, rfl⟩
  exact (mem_states _).2 (valid_run hR he u _ (valid_start he))

end DeficitCredit
