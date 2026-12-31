import GrandBraid.Dim
import GrandBraid.Tropicalization

/-!
# The permutation strata of a single cycle

A pair (gauge difference, score difference) on a cycle of length `k = m + 1` is balanced at every
shift exactly when it lies in one of `k!` linear spaces, one per permutation. Each has dimension
`k + 1` in a space of dimension `2 k`, and none contains another. The spaces do overlap.
-/

namespace GrandBraid

/-- Raw data on a cycle: gauge differences on the left, score differences on the right. -/
abbrev Raw (m : Nat) := (Fin (m + 1) ⊕ Fin (m + 1)) → Rat

/-- The forward list of raw data. -/
def Raw.x {m : Nat} (v : Raw m) : Fin (m + 1) → Rat := xs (v ∘ .inl) (v ∘ .inr)

/-- The backward list of raw data. -/
def Raw.y {m : Nat} (v : Raw m) : Fin (m + 1) → Rat := ys (v ∘ .inl) (v ∘ .inr)

/-- The linear space on which `p` matches forward entries to backward entries. -/
def Stratum {m : Nat} (p : Sym (m + 1)) (v : Raw m) : Prop := ∀ i, v.x i = v.y (p.to i)

/-- Balance at every shift. -/
def Compatible {m : Nat} (v : Raw m) : Prop := ∀ l, gap (List.ofFn v.x) (List.ofFn v.y) l = 0

/-- **The compatible set is the union of the `k!` strata.** -/
theorem compatible_iff_union {m : Nat} (v : Raw m) :
    Compatible v ↔ ∃ p ∈ allPerms (m + 1), Stratum p v := by
  unfold Compatible
  rw [gap_all_iff_perm, ofFn_perm_iff]
  exact ⟨fun ⟨p, h⟩ => ⟨p, mem_allPerms p, h⟩, fun ⟨p, _, h⟩ => ⟨p, h⟩⟩

/-- The same union in ordinary arithmetic, for positive edge ratios `X` and `Y`. -/
theorem ordinary_compatible_iff_union {k : Nat} (X Y : Fin k → Rat) (hX : ∀ i, 0 < X i)
    (hY : ∀ i, 0 < Y i) :
    (∀ t, 0 < t → linProd (List.ofFn X) t = linProd (List.ofFn Y) t) ↔
      ∃ p ∈ allPerms k, ∀ i, X i = Y (p.to i) := by
  have pos : ∀ Z : Fin k → Rat, (∀ i, 0 < Z i) → ∀ a ∈ List.ofFn Z, 0 < a := fun Z h a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact h i
  rw [linProd_all_iff_perm _ _ (pos X hX) (pos Y hY), ofFn_perm_iff]
  exact ⟨fun ⟨p, h⟩ => ⟨p, mem_allPerms p, h⟩, fun ⟨p, _, h⟩ => ⟨p, h⟩⟩

theorem stratum_subspace {m : Nat} (p : Sym (m + 1)) : Subspace (Stratum p) where
  add u v hu hv i := by
    have a := hu i; have b := hv i
    simp only [Raw.x, Raw.y, xs, ys, Function.comp] at *; grind
  smul c u hu i := by
    have a := hu i
    simp only [Raw.x, Raw.y, xs, ys, Function.comp] at *
    have b : c * _ = c * _ := congrArg (c * ·) a; grind

/-- Raw data with a prescribed balanced pair of lists and a prescribed first gauge. -/
theorem raw_of_lists {m : Nat} (x y : Fin (m + 1) → Rat) (h : fsum x = fsum y) (c : Rat) :
    ∃ v : Raw m, v.x = x ∧ v.y = y ∧ v (.inl 0) = c := by
  obtain ⟨α, σ, h0, hx, hy⟩ := inverse_zero_gauge x y h
  refine ⟨Sum.elim (fun i => α i + c) (fun i => σ i - c), ?_, ?_, ?_⟩
  · rw [← hx]; funext i
    show (σ i - c) + (α i + c) = σ i + α i; grind
  · rw [← hy]; funext i
    show (σ i - c) + (α (i + 1) + c) = σ i + α (i + 1); grind
  · show α 0 + c = c; grind

/-- The two lists and the first gauge determine the raw data. -/
theorem raw_ext {m : Nat} (u v : Raw m) (hx : u.x = v.x) (hy : u.y = v.y)
    (h0 : u (.inl 0) = v (.inl 0)) : u = v := by
  have h := inverse_unique_mod_shift _ _ _ _ hx hy
  have e : (v ∘ Sum.inl) 0 - (u ∘ Sum.inl) 0 = 0 := by simp only [Function.comp]; grind
  funext j
  cases j with
  | inl i => have := (h i).1; rw [e] at this; simp only [Function.comp] at this; grind
  | inr i => have := (h i).2; rw [e] at this; simp only [Function.comp] at this; grind

theorem linear_x {m : Nat} (i : Fin (m + 1)) : Linear fun v : Raw m => v.x i :=
  ⟨fun u v => by simp only [Raw.x, xs, Function.comp]; grind,
    fun c u => by simp only [Raw.x, xs, Function.comp]; grind⟩

theorem sum_through_sym {m : Nat} (p : Sym (m + 1)) (x : Fin (m + 1) → Rat) :
    fsum x = fsum fun i => x (p.inv i) := by
  have := total_perm (ofFn_sym_perm (fun i => x (p.inv i)) p)
  simp only [p.left] at this; exact this

/-- A point of a stratum with any chosen forward list and first gauge. -/
theorem stratum_point {m : Nat} (p : Sym (m + 1)) (x : Fin (m + 1) → Rat) (c : Rat) :
    ∃ v : Raw m, Stratum p v ∧ v.x = x ∧ v.y = (fun i => x (p.inv i)) ∧ v (.inl 0) = c := by
  obtain ⟨v, hx, hy, h0⟩ := raw_of_lists x _ (sum_through_sym p x) c
  exact ⟨v, fun i => by rw [hx, hy]; simp only [p.left], hx, hy, h0⟩

/-- **Every stratum has dimension `k + 1`**, that is, codimension `k - 1` in dimension `2 k`. -/
theorem stratum_dim {m : Nat} (p : Sym (m + 1)) : HasDim (Stratum p) (m + 2) := by
  have nd : (none :: (List.finRange (m + 1)).map some).Nodup := by
    refine List.nodup_cons.mpr ⟨by simp, ?_⟩
    exact List.Pairwise.map _ (fun _ _ h e => h (Option.some.inj e)) (List.nodup_finRange _)
  have := HasDim.of_list (S := Stratum p) _ nd
    (fun j (v : Raw m) => match j with | none => v (.inl 0) | some i => v.x i)
    (fun j => by cases j with
      | none => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      | some i => exact linear_x i)
    (fun (u v : Raw m) hu hv h => by
      have hx : u.x = v.x := funext fun i => h (some i) (by simp [List.mem_finRange])
      refine raw_ext u v hx (funext fun i => ?_) (h none (by simp))
      have a := hu (p.inv i); have b := hv (p.inv i)
      rw [p.right] at a b; rw [← a, ← b, hx])
    (fun c => by
      obtain ⟨v, h, hx, -, h0⟩ := stratum_point p (fun i => c (some i)) (c none)
      refine ⟨v, h, fun j _ => ?_⟩
      cases j with
      | none => exact h0
      | some i => exact congrFun hx i)
  simpa using this

/-- The ambient space has dimension `2 k`. -/
theorem raw_dim (m : Nat) : HasDim (fun _ : Raw m => True) (2 * (m + 1)) := by
  have := ambient_dim (m + 1) (m + 1)
  rwa [show m + 1 + (m + 1) = 2 * (m + 1) by omega] at this

/-- No stratum contains a different one. -/
theorem stratum_incomparable {m : Nat} (p r : Sym (m + 1))
    (h : ∀ v, Stratum p v → Stratum r v) : p = r := by
  obtain ⟨v, hv, hx, hy, -⟩ := stratum_point p (fun i => ((i.val : Nat) : Rat)) 0
  refine Sym.ext' fun i => ?_
  have := h v hv i
  rw [hx, hy] at this
  have e : i = p.inv (r.to i) := Fin.ext (Rat.natCast_inj.mp this)
  rw [e, p.right, ← e]

/-- The strata are listed without repetition and there are `k!` of them. -/
theorem strata_count (m : Nat) : (allPerms (m + 1)).length = fact (m + 1) ∧
    (allPerms (m + 1)).Pairwise fun p r => ¬ ∀ v, Stratum p v ↔ Stratum r v :=
  ⟨length_allPerms _, (nodup_allPerms _).imp fun hne h =>
    hne (stratum_incomparable _ _ fun v => (h v).mp)⟩

theorem strata_345 : (allPerms 3).length = 6 ∧ (allPerms 4).length = 24 ∧
    (allPerms 5).length = 120 := by
  simp only [length_allPerms]; decide

/-! ## Rotations -/

theorem sub_add_one {m : Nat} (i : Fin (m + 1)) : i - 1 + 1 = i := by grind

theorem add_sub_one {m : Nat} (i : Fin (m + 1)) : i + 1 - 1 = i := by grind

/-- Conjugation by the rotation of the cycle. -/
def Sym.turn {m : Nat} (p : Sym (m + 1)) : Sym (m + 1) where
  to i := p.to (i + 1) - 1
  inv i := p.inv (i + 1) - 1
  left i := by rw [sub_add_one, p.left, add_sub_one]
  right i := by rw [sub_add_one, p.right, add_sub_one]

/-- Data read from the next vertex on. -/
def Raw.turn {m : Nat} (v : Raw m) : Raw m :=
  Sum.elim (fun i => v (.inl (i + 1))) fun i => v (.inr (i + 1))

/-- Rotating the cycle permutes the strata by conjugation. -/
theorem stratum_turn {m : Nat} (p : Sym (m + 1)) (v : Raw m) :
    Stratum p.turn v.turn ↔ Stratum p v := by
  have hx : ∀ i, v.turn.x i = v.x (i + 1) := fun _ => rfl
  have hy : ∀ i, v.turn.y i = v.y (i + 1) := fun _ => rfl
  constructor
  · intro h i
    have := h (i - 1)
    rw [hx, hy] at this
    simpa only [Sym.turn, sub_add_one] using this
  · intro h i
    rw [hx, hy]; simp only [Sym.turn, sub_add_one]; exact h (i + 1)

/-- A permutation as its list of values. -/
def Sym.code {k : Nat} (p : Sym k) : List Nat := List.ofFn fun i => (p.to i).val

/-- Whether a permutation comes first, in dictionary order, among its rotations. -/
def Sym.isLeast {m : Nat} (p : Sym (m + 1)) : Bool :=
  (List.range (m + 1)).all fun n => !(decide ((Nat.repeat Sym.turn n p).code < p.code))

/-- Orbits of strata under rotation, counted by their first representatives. -/
theorem orbit_counts : (allPerms 3).countP Sym.isLeast = 4 ∧
    (allPerms 4).countP Sym.isLeast = 10 ∧ (allPerms 5).countP Sym.isLeast = 28 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Triangles -/

/-- On a triangle the six strata are four cases: constant gauge difference, constant score
difference, constant `σ i + α i + α (i + 1)`, or one of three cases with two equal gauges and two
equal scores. These are the additive forms of the four cases for ordinary blends. -/
theorem triangle_four_cases (v : Raw 2) :
    let α := fun i => v (.inl i)
    let σ := fun i => v (.inr i)
    Compatible v ↔
      (α 0 = α 1 ∧ α 1 = α 2) ∨ (σ 0 = σ 1 ∧ σ 1 = σ 2) ∨
      (σ 0 + α 0 + α 1 = σ 1 + α 1 + α 2 ∧ σ 1 + α 1 + α 2 = σ 2 + α 2 + α 0) ∨
      ((α 0 = α 1 ∧ σ 1 = σ 2) ∨ (α 1 = α 2 ∧ σ 2 = σ 0) ∨ (α 2 = α 0 ∧ σ 0 = σ 1)) := by
  intro α σ
  have x : ∀ i, v.x i = σ i + α i := fun _ => rfl
  have y0 : v.y 0 = σ 0 + α 1 := rfl
  have y1 : v.y 1 = σ 1 + α 2 := rfl
  have y2 : v.y 2 = σ 2 + α 0 := rfl
  rw [compatible_iff_union]
  constructor
  · rintro ⟨p, -, h⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have n1 : p.to 0 ≠ p.to 1 := fun e => absurd (p.inj e) (by decide)
    have n2 : p.to 1 ≠ p.to 2 := fun e => absurd (p.inj e) (by decide)
    have n3 : p.to 0 ≠ p.to 2 := fun e => absurd (p.inj e) (by decide)
    rw [x] at h0 h1 h2
    have three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases three (p.to 0) with a | a | a <;> rcases three (p.to 1) with b | b | b <;>
      rcases three (p.to 2) with c | c | c <;> rw [a, b] at n1 <;> rw [b, c] at n2 <;>
      rw [a, c] at n3 <;> first | exact absurd rfl n1 | exact absurd rfl n2 | exact absurd rfl n3 | skip
    all_goals rw [a] at h0; rw [b] at h1; rw [c] at h2
    all_goals simp only [y0, y1, y2] at h0 h1 h2
    all_goals clear x y0 y1 y2 h n1 n2 n3
    all_goals grind
  · intro h
    have mk : ∀ (f g : Fin 3 → Fin 3) (hl : ∀ i, g (f i) = i) (hr : ∀ i, f (g i) = i),
        v.x 0 = v.y (f 0) → v.x 1 = v.y (f 1) → v.x 2 = v.y (f 2) →
        ∃ p ∈ allPerms 3, Stratum p v := fun f g hl hr a b c =>
      ⟨⟨f, g, hl, hr⟩, mem_allPerms _, fun i => by
        match i with
        | 0 => exact a
        | 1 => exact b
        | 2 => exact c⟩
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact mk id id (by decide) (by decide) (by rw [x]; show _ = v.y 0; grind)
        (by rw [x]; show _ = v.y 1; grind) (by rw [x]; show _ = v.y 2; grind)
    · exact mk (· - 1) (· + 1) (by decide) (by decide) (by rw [x]; show _ = v.y 2; grind)
        (by rw [x]; show _ = v.y 0; grind) (by rw [x]; show _ = v.y 1; grind)
    · exact mk (· + 1) (· - 1) (by decide) (by decide) (by rw [x]; show _ = v.y 1; grind)
        (by rw [x]; show _ = v.y 2; grind) (by rw [x]; show _ = v.y 0; grind)
    · exact mk (fun i => 0 - i) (fun i => 0 - i) (by decide) (by decide)
        (by rw [x]; show _ = v.y 0; grind) (by rw [x]; show _ = v.y 2; grind)
        (by rw [x]; show _ = v.y 1; grind)
    · exact mk (fun i => 2 - i) (fun i => 2 - i) (by decide) (by decide)
        (by rw [x]; show _ = v.y 2; grind) (by rw [x]; show _ = v.y 1; grind)
        (by rw [x]; show _ = v.y 0; grind)
    · exact mk (fun i => 1 - i) (fun i => 1 - i) (by decide) (by decide)
        (by rw [x]; show _ = v.y 1; grind) (by rw [x]; show _ = v.y 0; grind)
        (by rw [x]; show _ = v.y 2; grind)

/-- A pair with constant neither in gauges nor in scores that is still balanced at every shift. -/
theorem third_case_example :
    let v : Raw 2 := Sum.elim (fun i => [-1, 0, 1][i]) fun i => [1, -1, 0][i]
    List.ofFn v.x = [0, -1, 1] ∧ List.ofFn v.y = [1, 0, -1] ∧ Compatible v := by
  intro v
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine (triangle_four_cases v).mpr ?_
  exact Or.inr (Or.inr (Or.inl ⟨by decide +kernel, by decide +kernel⟩))

end GrandBraid
