import GrandBraid.Strata

/-!
# Two cycles sharing one edge

Two cycles of length `k = n + 2` share the edge `0 → 1`. The graph has `2 n + 2` vertices and
`2 n + 3` edges. For `n = 1` it is the diamond (the complete graph on four vertices minus an edge),
for `n = 2` the domino (two squares side by side).
-/

namespace GrandBraid

/-- Gauge differences on the vertices and score differences on the edges. -/
abbrev Net (n : Nat) := (Fin (2 * n + 2) ⊕ Fin (2 * n + 3)) → Rat

/-- Vertices of the first cycle: `0, 1, ..., k - 1`. -/
def vert1 {n : Nat} (i : Fin (n + 2)) : Fin (2 * n + 2) := ⟨i.val, by omega⟩

/-- Vertices of the second cycle: `0, 1, k, ..., 2 k - 3`. -/
def vert2 {n : Nat} (i : Fin (n + 2)) : Fin (2 * n + 2) :=
  ⟨if i.val ≤ 1 then i.val else i.val + n, by split <;> omega⟩

/-- Edges of the first cycle: `0, ..., k - 1`. -/
def edge1 {n : Nat} (i : Fin (n + 2)) : Fin (2 * n + 3) := ⟨i.val, by omega⟩

/-- Edges of the second cycle: `0, k, ..., 2 k - 2`. -/
def edge2 {n : Nat} (i : Fin (n + 2)) : Fin (2 * n + 3) :=
  ⟨if i.val = 0 then 0 else i.val + n + 1, by split <;> omega⟩

def Net.first {n : Nat} (v : Net n) : Raw (n + 1) :=
  Sum.elim (fun i => v (.inl (vert1 i))) fun i => v (.inr (edge1 i))

def Net.second {n : Nat} (v : Net n) : Raw (n + 1) :=
  Sum.elim (fun i => v (.inl (vert2 i))) fun i => v (.inr (edge2 i))

/-- Both cycles compatible, through the permutations `p` and `r`. -/
def Joint {n : Nat} (p r : Sym (n + 2)) (v : Net n) : Prop :=
  Stratum (m := n + 1) p v.first ∧ Stratum (m := n + 1) r v.second

theorem glue_vertices {n : Nat} (a b : Fin (n + 2) → Rat) (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    ∃ p : Fin (2 * n + 2) → Rat, (∀ i, p (vert1 i) = a i) ∧ ∀ i, p (vert2 i) = b i := by
  refine ⟨fun j => if h : j.val < n + 2 then a ⟨j.val, h⟩ else b ⟨j.val - n, by omega⟩,
    fun i => by simp [vert1], fun i => ?_⟩
  by_cases k : i.val ≤ 1
  · have : i = 0 ∨ i = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp k with e | e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases this with e | e <;> subst e <;> simp [vert2] <;> assumption
  · have h : ¬ i.val + n < n + 2 := by omega
    simp [vert2, k, h]

theorem glue_edges {n : Nat} (a b : Fin (n + 2) → Rat) (h0 : a 0 = b 0) :
    ∃ s : Fin (2 * n + 3) → Rat, (∀ i, s (edge1 i) = a i) ∧ ∀ i, s (edge2 i) = b i := by
  refine ⟨fun j => if h : j.val < n + 2 then a ⟨j.val, h⟩ else b ⟨j.val - (n + 1), by omega⟩,
    fun i => by simp [edge1], fun i => ?_⟩
  by_cases k : i.val = 0
  · have : i = 0 := Fin.ext k
    subst this; simpa [edge2] using h0
  · have h : ¬ i.val + n + 1 < n + 2 := by omega
    have e : i.val + n + 1 - (n + 1) = i.val := by omega
    simp [edge2, k, h, e]

theorem net_ext {n : Nat} {u v : Net n} (h1 : u.first = v.first) (h2 : u.second = v.second) :
    u = v := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j.val < n + 2
    · exact congrFun h1 (.inl ⟨j.val, h⟩)
    · have := congrFun h2 (.inl ⟨j.val - n, by omega⟩)
      have e : vert2 (n := n) ⟨j.val - n, by omega⟩ = j := by
        ext; simp only [vert2]; split <;> omega
      simp only [Net.second, Sum.elim_inl, e] at this; exact this
  | inr j =>
    by_cases h : j.val < n + 2
    · exact congrFun h1 (.inr ⟨j.val, h⟩)
    · have := congrFun h2 (.inr ⟨j.val - (n + 1), by omega⟩)
      have e : edge2 (n := n) ⟨j.val - (n + 1), by omega⟩ = j := by
        ext; simp only [edge2]; split <;> omega
      simp only [Net.second, Sum.elim_inr, e] at this; exact this

/-- The two cycles agree on the shared edge. -/
theorem shared {n : Nat} (v : Net n) : v.first.x 0 = v.second.x 0 ∧ v.first.y 0 = v.second.y 0 ∧
    v.first (.inl 0) = v.second (.inl 0) := ⟨rfl, rfl, rfl⟩

/-- Joint points with chosen forward lists. Only the two shared values must agree. -/
theorem net_point {n : Nat} (p r : Sym (n + 2)) (x z : Fin (n + 2) → Rat) (c : Rat)
    (h0 : x 0 = z 0) (h1 : x (p.inv 0) = z (r.inv 0)) :
    ∃ v : Net n, Joint p r v ∧ v.first.x = x ∧ v.second.x = z ∧
      v.first.y = (fun i => x (p.inv i)) ∧ v.second.y = (fun i => z (r.inv i)) ∧
      v (.inl 0) = c := by
  obtain ⟨a, ha, ax, ay, a0⟩ := stratum_point (m := n + 1) p x c
  obtain ⟨b, hb, bx, byy, b0⟩ := stratum_point (m := n + 1) r z c
  have ex : a (.inr 0) + a (.inl 0) = b (.inr 0) + b (.inl 0) := by
    have s1 := congrFun ax 0; have s2 := congrFun bx 0
    have : a.x 0 = b.x 0 := by rw [s1, s2]; exact h0
    exact this
  have ey : a (.inr 0) + a (.inl 1) = b (.inr 0) + b (.inl 1) := by
    have s1 := congrFun ay 0; have s2 := congrFun byy 0
    have : a.y 0 = b.y 0 := by rw [s1, s2]; exact h1
    have o : (0 : Fin (n + 1 + 1)) + 1 = 1 := by simp
    simp only [Raw.y, ys, o] at this; exact this
  obtain ⟨g, g1, g2⟩ := glue_vertices (fun i => a (.inl i)) (fun i => b (.inl i))
    (a0.trans b0.symm) (by grind)
  obtain ⟨s, s1, s2⟩ := glue_edges (fun i => a (.inr i)) (fun i => b (.inr i)) (by grind)
  let v : Net n := Sum.elim g s
  have e1 : v.first = a := funext fun j => by cases j; exact g1 _; exact s1 _
  have e2 : v.second = b := funext fun j => by cases j; exact g2 _; exact s2 _
  refine ⟨v, ⟨by rw [e1]; exact ha, by rw [e2]; exact hb⟩, by rw [e1, ax], by rw [e2, bx],
    by rw [e1, ay], by rw [e2, byy], ?_⟩
  have := congrFun e1 (.inl 0)
  rw [a0] at this; exact this

theorem y_of_stratum {m : Nat} {p : Sym (m + 1)} {v : Raw m} (h : Stratum p v) (i : Fin (m + 1)) :
    v.y i = v.x (p.inv i) := by rw [h, p.right]

/-- Joint points are determined by the first gauge and both forward lists. -/
theorem joint_ext {n : Nat} {p r : Sym (n + 2)} {u v : Net n} (hu : Joint p r u)
    (hv : Joint p r v) (h1 : u.first.x = v.first.x) (h2 : u.second.x = v.second.x)
    (h0 : u (.inl 0) = v (.inl 0)) : u = v := by
  refine net_ext (raw_ext _ _ h1 (funext fun i => ?_) h0) (raw_ext _ _ h2 (funext fun i => ?_) h0)
  · rw [y_of_stratum hu.1, y_of_stratum hv.1, h1]
  · rw [y_of_stratum hu.2, y_of_stratum hv.2, h2]

/-! ## Dimensions -/

theorem joint_dim_of {n : Nat} (p r : Sym (n + 2)) (A B : List (Fin (n + 2))) (hA : A.Nodup)
    (hB : B.Nodup)
    (inj : ∀ x x' z z' : Fin (n + 2) → Rat, x 0 = z 0 → x (p.inv 0) = z (r.inv 0) →
      x' 0 = z' 0 → x' (p.inv 0) = z' (r.inv 0) →
      (∀ i ∈ A, x i = x' i) → (∀ i ∈ B, z i = z' i) → x = x' ∧ z = z')
    (surj : ∀ f g : Fin (n + 2) → Rat, ∃ x z : Fin (n + 2) → Rat, x 0 = z 0 ∧
      x (p.inv 0) = z (r.inv 0) ∧ (∀ i ∈ A, x i = f i) ∧ ∀ i ∈ B, z i = g i) :
    HasDim (Joint p r) (A.length + B.length + 1) := by
  have nd : (none :: (A.map (some ∘ Sum.inl) ++ B.map (some ∘ Sum.inr)) :
      List (Option (Fin (n + 2) ⊕ Fin (n + 2)))).Nodup := by
    refine List.nodup_cons.mpr ⟨by simp, List.nodup_append.mpr ⟨?_, ?_, ?_⟩⟩
    · exact List.Pairwise.map _ (fun _ _ h e => h (Sum.inl.inj (Option.some.inj e))) hA
    · exact List.Pairwise.map _ (fun _ _ h e => h (Sum.inr.inj (Option.some.inj e))) hB
    · intro x hx y hy e
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
      simp at e
  have side : ∀ v : Net n, Joint p r v → v.first.x 0 = v.second.x 0 ∧
      v.first.x (p.inv 0) = v.second.x (r.inv 0) := fun v hv => by
    have s := shared v
    refine ⟨s.1, ?_⟩
    rw [← y_of_stratum hv.1, ← y_of_stratum hv.2]; exact s.2.1
  have := HasDim.of_list (S := Joint p r) _ nd
    (fun j (v : Net n) => match j with
      | none => v (.inl 0)
      | some (.inl i) => v.first.x i
      | some (.inr i) => v.second.x i)
    (fun j => by
      match j with
      | none => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      | some (.inl i) => exact ⟨fun (u v : Net n) => (linear_x i).add u.first v.first,
          fun c (u : Net n) => (linear_x i).smul c u.first⟩
      | some (.inr i) => exact ⟨fun (u v : Net n) => (linear_x i).add u.second v.second,
          fun c (u : Net n) => (linear_x i).smul c u.second⟩)
    (fun (u v : Net n) hu hv h => by
      have a := side u hu; have b := side v hv
      have k := inj u.first.x v.first.x u.second.x v.second.x a.1 a.2 b.1 b.2
        (fun i hi => h (some (.inl i)) (by simp [hi]))
        (fun i hi => h (some (.inr i)) (by simp [hi]))
      exact joint_ext hu hv k.1 k.2 (h none (by simp)))
    (fun c => by
      obtain ⟨x, z, h0, h1, h2, h3⟩ := surj (fun i => c (some (.inl i))) fun i => c (some (.inr i))
      obtain ⟨v, hv, vx, vz, -, -, v0⟩ := net_point p r x z (c none) h0 h1
      refine ⟨v, hv, fun j hj => ?_⟩
      match j with
      | none => exact v0
      | some (.inl i) =>
        show v.first.x i = _
        rw [vx]; exact h2 i (by simpa using hj)
      | some (.inr i) =>
        show v.second.x i = _
        rw [vz]; exact h3 i (by simpa using hj))
  simpa using this

theorem inv_zero_iff {n : Nat} (p : Sym (n + 2)) : p.inv 0 = 0 ↔ p.to 0 = 0 :=
  ⟨fun h => by have := p.right 0; rwa [h] at this, fun h => by have := p.left 0; rwa [h] at this⟩

theorem erase_facts {k : Nat} (a : Fin k) :
    ((List.finRange k).erase a).Nodup ∧ ((List.finRange k).erase a).length = k - 1 ∧
      ∀ i, i ∈ (List.finRange k).erase a ↔ i ≠ a := by
  have nd := List.nodup_finRange k
  refine ⟨nd.erase a, by rw [List.length_erase_of_mem (List.mem_finRange a)]; simp, fun i => ?_⟩
  rw [nd.mem_erase_iff]; simp [List.mem_finRange]

theorem erase_erase_facts {k : Nat} (a b : Fin k) (hab : b ≠ a) :
    (((List.finRange k).erase a).erase b).Nodup ∧
      (((List.finRange k).erase a).erase b).length = k - 2 ∧
      ∀ i, i ∈ ((List.finRange k).erase a).erase b ↔ i ≠ a ∧ i ≠ b := by
  obtain ⟨h1, h2, h3⟩ := erase_facts a
  refine ⟨h1.erase b, by rw [List.length_erase_of_mem ((h3 b).mpr hab), h2]; omega, fun i => ?_⟩
  rw [h1.mem_erase_iff, h3]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **Shared-edge rank rule.** For cycles of length `k = n + 2` the joint space has dimension `2 k`
when both permutations fix position `0`, and `2 k - 1` otherwise. The ambient dimension is
`4 k - 3`. -/
theorem joint_dim {n : Nat} (p r : Sym (n + 2)) :
    HasDim (Joint p r) (if p.to 0 = 0 ∧ r.to 0 = 0 then 2 * n + 4 else 2 * n + 3) := by
  have full := List.nodup_finRange (n + 2)
  have mem : ∀ i, i ∈ List.finRange (n + 2) := List.mem_finRange
  by_cases hr : r.to 0 = 0
  · have r0 := (inv_zero_iff r).mpr hr
    by_cases hp : p.to 0 = 0
    · have p0 := (inv_zero_iff p).mpr hp
      obtain ⟨e1, e2, e3⟩ := erase_facts (0 : Fin (n + 2))
      have := joint_dim_of p r _ _ full e1
        (fun x x' z z' a _ a' _ hA hB => by
          have hx : x = x' := funext fun i => hA i (mem i)
          refine ⟨hx, funext fun i => ?_⟩
          by_cases k : i = 0
          · subst k; rw [← a, ← a', hx]
          · exact hB i ((e3 i).mpr k))
        (fun f g => ⟨f, fun i => if i = 0 then f 0 else g i, by simp, by simp [p0, r0],
          fun _ _ => rfl, fun i hi => by simp [(e3 i).mp hi]⟩)
      rw [e2, List.length_finRange] at this
      simp only [hp, hr, and_self, ite_true]
      rwa [show n + 2 + (n + 2 - 1) + 1 = 2 * n + 4 by omega] at this
    · have p0 : p.inv 0 ≠ 0 := fun h => hp ((inv_zero_iff p).mp h)
      obtain ⟨e1, e2, e3⟩ := erase_erase_facts (0 : Fin (n + 2)) (p.inv 0) p0
      have := joint_dim_of p r _ _ e1 full
        (fun x x' z z' a b a' b' hA hB => by
          have hz : z = z' := funext fun i => hB i (mem i)
          refine ⟨funext fun i => ?_, hz⟩
          by_cases k : i = 0
          · subst k; rw [a, a', hz]
          · by_cases k' : i = p.inv 0
            · subst k'; rw [b, b', hz]
            · exact hA i ((e3 i).mpr ⟨k, k'⟩))
        (fun f g => ⟨fun i => if i = 0 then g 0 else if i = p.inv 0 then g 0 else f i, g,
          by simp, by simp [r0],
          fun i hi => by simp [((e3 i).mp hi).1, ((e3 i).mp hi).2], fun _ _ => rfl⟩)
      rw [e2, List.length_finRange] at this
      simp only [hp, false_and, ite_false]
      rwa [show n + 2 - 2 + (n + 2) + 1 = 2 * n + 3 by omega] at this
  · have r0 : r.inv 0 ≠ 0 := fun h => hr ((inv_zero_iff r).mp h)
    obtain ⟨e1, e2, e3⟩ := erase_erase_facts (0 : Fin (n + 2)) (r.inv 0) r0
    have := joint_dim_of p r _ _ full e1
      (fun x x' z z' a b a' b' hA hB => by
        have hx : x = x' := funext fun i => hA i (mem i)
        refine ⟨hx, funext fun i => ?_⟩
        by_cases k : i = 0
        · subst k; rw [← a, ← a', hx]
        · by_cases k' : i = r.inv 0
          · subst k'; rw [← b, ← b', hx]
          · exact hB i ((e3 i).mpr ⟨k, k'⟩))
      (fun f g => ⟨f, fun i => if i = 0 then f 0 else if i = r.inv 0 then f (p.inv 0) else g i,
        by simp, by simp [r0], fun _ _ => rfl,
        fun i hi => by simp [((e3 i).mp hi).1, ((e3 i).mp hi).2]⟩)
    rw [e2, List.length_finRange] at this
    simp only [hr, and_false, ite_false]
    rwa [show n + 2 + (n + 2 - 2) + 1 = 2 * n + 3 by omega] at this

/-- The ambient space of the two-cycle graph. -/
theorem net_dim (n : Nat) : HasDim (fun _ : Net n => True) (4 * n + 5) := by
  have := ambient_dim (2 * n + 2) (2 * n + 3)
  rwa [show 2 * n + 2 + (2 * n + 3) = 4 * n + 5 by omega] at this

/-! ## Containment and maximal spaces -/

/-- Distinct forward entries leave only one matching. -/
theorem matching_unique {m : Nat} {p s : Sym (m + 1)} {v : Raw m} {x : Fin (m + 1) → Rat}
    (hx : v.x = x) (hy : v.y = fun i => x (p.inv i)) (inj : ∀ i j, x i = x j → i = j)
    (h : Stratum s v) : s = p := by
  refine Sym.ext' fun i => ?_
  have := h i
  rw [hx, hy] at this
  have e := inj _ _ this
  rw [e, p.right, ← e]

theorem val_inj {k : Nat} (i j : Fin k) (h : (i.val : Rat) = (j.val : Rat)) : i = j :=
  Fin.ext (Rat.natCast_inj.mp h)

/-- Entries `0` at position `0`, `1` at position `t`, and `i + 2` elsewhere. -/
def spread {k : Nat} (t i : Fin (k + 1)) : Rat :=
  ((if i = 0 then 0 else if i = t then 1 else i.val + 2 : Nat) : Rat)

theorem spread_inj {k : Nat} (t : Fin (k + 1)) (i j : Fin (k + 1))
    (h : spread t i = spread t j) : i = j := by
  have := Rat.natCast_inj.mp h
  ext; grind

theorem joint_subset_unique {n : Nat} {p r p' r' : Sym (n + 2)}
    (hf : p.to 0 = 0 ↔ r.to 0 = 0) (h : ∀ v, Joint p r v → Joint p' r' v) : p' = p ∧ r' = r := by
  by_cases hp : p.to 0 = 0
  · have p0 := (inv_zero_iff p).mpr hp
    have r0 := (inv_zero_iff r).mpr (hf.mp hp)
    obtain ⟨v, hv, a, b, c, d, -⟩ := net_point p r (fun i => (i.val : Rat))
      (fun i => (i.val : Rat)) 0 rfl (by rw [p0, r0])
    have := h v hv
    exact ⟨matching_unique a c val_inj this.1, matching_unique b d val_inj this.2⟩
  · have p0 : p.inv 0 ≠ 0 := fun h => hp ((inv_zero_iff p).mp h)
    have r0 : r.inv 0 ≠ 0 := fun h => hp (hf.mpr ((inv_zero_iff r).mp h))
    obtain ⟨v, hv, a, b, c, d, -⟩ := net_point p r (spread (p.inv 0)) (spread (r.inv 0)) 0
      (by simp [spread]) (by simp [spread, p0, r0])
    have := h v hv
    exact ⟨matching_unique a c (spread_inj _) this.1, matching_unique b d (spread_inj _) this.2⟩

/-- Reroute a permutation so that it fixes position `0`. -/
def Sym.fix {m : Nat} (p : Sym (m + 1)) : Sym (m + 1) where
  to i := if i = 0 then 0 else if i = p.inv 0 then p.to 0 else p.to i
  inv j := if j = 0 then 0 else if j = p.to 0 then p.inv 0 else p.inv j
  left i := by
    have h1 := p.left i; have h2 := p.right 0; have h3 := p.left 0
    by_cases a : i = 0
    · simp [a]
    · by_cases b : i = p.inv 0
      · by_cases c : p.to 0 = 0
        · rw [c] at h3; exact absurd (b.trans h3) a
        · have a' : p.inv 0 ≠ 0 := fun e => a (b.trans e)
          simp [b, c, a']
      · have c : p.to i ≠ 0 := fun e => b (by rw [← e, h1])
        have d : p.to i ≠ p.to 0 := fun e => a (p.inj e)
        simp [a, b, c, d, h1]
  right j := by
    have h1 := p.right j; have h2 := p.right 0; have h3 := p.left 0
    by_cases a : j = 0
    · simp [a]
    · by_cases b : j = p.to 0
      · by_cases c : p.inv 0 = 0
        · rw [c] at h2; exact absurd (b.trans h2) a
        · have a' : p.to 0 ≠ 0 := fun e => a (b.trans e)
          simp [b, c, a']
      · have c : p.inv j ≠ 0 := fun e => b (by rw [← e, h1])
        have d : p.inv j ≠ p.inv 0 := fun e => a (by rw [← h1, e, h2])
        simp [a, b, c, d, h1]

theorem Sym.fix_zero {m : Nat} (p : Sym (m + 1)) : p.fix.to 0 = 0 := by simp [Sym.fix]

/-- When the shared edge has equal forward and backward entries, rerouting costs nothing. -/
theorem stratum_fix {m : Nat} {p : Sym (m + 1)} {v : Raw m} (h : Stratum p v)
    (h0 : v.x 0 = v.y 0) : Stratum p.fix v := by
  intro i
  by_cases a : i = 0
  · subst a; rw [p.fix_zero]; exact h0
  · by_cases b : i = p.inv 0
    · have : p.fix.to i = p.to 0 := by
        show (if i = 0 then 0 else if i = p.inv 0 then p.to 0 else p.to i) = p.to 0
        rw [ite_eq_right a, ite_eq_left b]
      rw [this, ← h 0, h0, h i, b, p.right]
    · have : p.fix.to i = p.to i := by simp [Sym.fix, a, b]
      rw [this]; exact h i

/-- A joint space is maximal when no other joint space is strictly larger. -/
def Maximal {n : Nat} (p r : Sym (n + 2)) : Prop :=
  ∀ p' r' : Sym (n + 2), (∀ v, Joint p r v → Joint p' r' v) → ∀ v, Joint p' r' v → Joint p r v

/-- **The maximal joint spaces** are those where both permutations fix position `0` or neither
does. -/
theorem maximal_iff {n : Nat} (p r : Sym (n + 2)) :
    Maximal p r ↔ (p.to 0 = 0 ↔ r.to 0 = 0) := by
  constructor
  · intro h
    refine Classical.byContradiction fun hf => ?_
    have up : ∀ v, Joint p r v → Joint p.fix r.fix v := fun v hv => by
      have s := shared v
      have eq : v.first.x 0 = v.first.y 0 := by
        by_cases k : p.to 0 = 0
        · have := hv.1 0; rwa [k] at this
        · have k' : r.to 0 = 0 := Classical.byContradiction fun e => hf ⟨fun a => absurd a k,
            fun a => absurd a e⟩
          have := hv.2 0; rw [k'] at this; rw [s.1, s.2.1]; exact this
      exact ⟨stratum_fix hv.1 eq, stratum_fix hv.2 (by rw [← s.1, ← s.2.1]; exact eq)⟩
    have e := joint_subset_unique (by simp [Sym.fix_zero]) (h _ _ up)
    refine hf ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [e.2]; exact r.fix_zero
    · rw [e.1]; exact p.fix_zero
  · intro hf p' r' h
    obtain ⟨rfl, rfl⟩ := joint_subset_unique hf h
    exact fun v hv => hv

/-- Entries `0` at positions `0` and `t`, and the position itself elsewhere. -/
def dup {k : Nat} (t i : Fin (k + 1)) : Rat := ((if i = t then 0 else i.val : Nat) : Rat)

theorem dup_unique {m : Nat} {p s : Sym (m + 1)} {v : Raw m} (hp : p.to 0 ≠ 0) (hs : s.to 0 ≠ 0)
    (hx : v.x = dup (p.inv 0)) (hy : v.y = fun i => dup (p.inv 0) (p.inv i))
    (h : Stratum s v) : s = p := by
  have key : ∀ i, i = p.inv (s.to i) ∨ (i = 0 ∧ p.inv (s.to i) = p.inv 0) ∨
      (i = p.inv 0 ∧ p.inv (s.to i) = 0) := fun i => by
    have := h i
    rw [hx, hy] at this
    have := Rat.natCast_inj.mp this
    by_cases a : i = p.inv 0 <;> by_cases b : p.inv (s.to i) = p.inv 0
    · exact Or.inl (a.trans b.symm)
    · exact Or.inr (Or.inr ⟨a, by rw [ite_eq_left a, ite_eq_right b] at this; exact Fin.ext this.symm⟩)
    · exact Or.inr (Or.inl ⟨by rw [ite_eq_right a, ite_eq_left b] at this; exact Fin.ext this, b⟩)
    · rw [ite_eq_right a, ite_eq_right b] at this; exact Or.inl (Fin.ext this)
  have pinj : ∀ a b, p.inv a = p.inv b → a = b := fun a b e => by rw [← p.right a, e, p.right]
  have zero : s.to 0 = p.to 0 := by
    rcases key 0 with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [e, p.right, ← e]
    · exact absurd (pinj _ _ e) hs
    · exact absurd (by have := p.right 0; rwa [← e] at this) hp
  refine Sym.ext' fun i => ?_
  rcases key i with e | ⟨e, -⟩ | ⟨e, e'⟩
  · rw [e, p.right, ← e]
  · rw [e]; exact zero
  · have : s.to i = s.to 0 := by rw [zero, ← p.right (s.to i), e']
    have := s.inj this
    exact absurd (by have k := p.right 0; rwa [← e, this] at k) hp

/-- Different pairs of permutations give different joint spaces. -/
theorem joint_distinct {n : Nat} {p r p' r' : Sym (n + 2)}
    (h : ∀ v, Joint p r v ↔ Joint p' r' v) : p = p' ∧ r = r' := by
  by_cases f : p.to 0 = 0 ↔ r.to 0 = 0
  · have := joint_subset_unique f fun v => (h v).mp
    exact ⟨this.1.symm, this.2.symm⟩
  by_cases f' : p'.to 0 = 0 ↔ r'.to 0 = 0
  · exact joint_subset_unique f' fun v => (h v).mpr
  by_cases hp : p.to 0 = 0
  · have hr : r.to 0 ≠ 0 := fun e => f ⟨fun _ => e, fun _ => hp⟩
    have p0 := (inv_zero_iff p).mpr hp
    obtain ⟨v, hv, a, b, c, d, -⟩ := net_point p r (fun i => (i.val : Rat)) (dup (r.inv 0)) 0
      (by simp [dup]) (by rw [p0]; simp [dup])
    have k := (h v).mp hv
    have e := matching_unique a c val_inj k.1
    subst e
    have hr' : r'.to 0 ≠ 0 := fun e => f' ⟨fun _ => e, fun _ => hp⟩
    exact ⟨rfl, (dup_unique hr hr' b d k.2).symm⟩
  · have hr : r.to 0 = 0 := Classical.byContradiction fun e => f ⟨fun a => absurd a hp,
      fun a => absurd a e⟩
    have r0 := (inv_zero_iff r).mpr hr
    obtain ⟨v, hv, a, b, c, d, -⟩ := net_point p r (dup (p.inv 0)) (fun i => (i.val : Rat)) 0
      (by simp [dup]) (by rw [r0]; simp [dup])
    have k := (h v).mp hv
    have e := matching_unique b d val_inj k.2
    subst e
    have hp' : p'.to 0 ≠ 0 := fun e => f' ⟨fun _ => hr, fun _ => e⟩
    exact ⟨(dup_unique hp hp' a c k.1).symm, rfl⟩

/-! ## Census of the diamond and the domino -/

/-- All pairs of permutations. -/
def pairs (k : Nat) : List (Sym k × Sym k) :=
  (allPerms k).flatMap fun p => (allPerms k).map fun r => (p, r)

/-- Both permutations fix position `0`. -/
def bothFix {n : Nat} (c : Sym (n + 2) × Sym (n + 2)) : Bool :=
  decide (c.1.to 0 = 0) && decide (c.2.to 0 = 0)

/-- Both or neither fix position `0`. -/
def isMaximal {n : Nat} (c : Sym (n + 2) × Sym (n + 2)) : Bool :=
  decide (c.1.to 0 = 0) == decide (c.2.to 0 = 0)

theorem isMaximal_iff {n : Nat} (c : Sym (n + 2) × Sym (n + 2)) :
    isMaximal c = true ↔ Maximal c.1 c.2 := by
  rw [maximal_iff]; unfold isMaximal
  by_cases a : c.1.to 0 = 0 <;> by_cases b : c.2.to 0 = 0 <;> simp [a, b]

/-- **Diamond.** 9 variables and 36 pairs: 4 spaces of dimension 6 and 32 of dimension 5, of
which 20 are maximal. -/
theorem diamond_census :
    HasDim (fun _ : Net 1 => True) 9 ∧
    (∀ c : Sym 3 × Sym 3, HasDim (Joint (n := 1) c.1 c.2) (if bothFix (n := 1) c then 6 else 5)) ∧
    (pairs 3).length = 36 ∧ (pairs 3).countP (bothFix (n := 1)) = 4 ∧
    (pairs 3).countP (fun c => !bothFix (n := 1) c) = 32 ∧
    (pairs 3).countP (isMaximal (n := 1)) = 20 := by
  refine ⟨net_dim 1, fun c => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  have := joint_dim (n := 1) c.1 c.2
  simpa [bothFix] using this

/-- **Domino.** 13 variables and 576 pairs: 36 spaces of dimension 8 and 540 of dimension 7, of
which 360 are maximal. -/
theorem domino_census :
    HasDim (fun _ : Net 2 => True) 13 ∧
    (∀ c : Sym 4 × Sym 4, HasDim (Joint (n := 2) c.1 c.2) (if bothFix (n := 2) c then 8 else 7)) ∧
    (pairs 4).length = 576 ∧ (pairs 4).countP (bothFix (n := 2)) = 36 ∧
    (pairs 4).countP (fun c => !bothFix (n := 2) c) = 540 ∧
    (pairs 4).countP (isMaximal (n := 2)) = 360 := by
  refine ⟨net_dim 2, fun c => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  have := joint_dim (n := 2) c.1 c.2
  simpa [bothFix] using this

/-! ## Balance on both cycles is global balance -/

/-- Edge differences that sum to zero on both cycles are a gradient on the whole graph. -/
theorem global_potential {n : Nat} (w : Fin (2 * n + 3) → Rat)
    (h1 : fsum (fun i : Fin (n + 2) => w (edge1 i)) = 0)
    (h2 : fsum (fun i : Fin (n + 2) => w (edge2 i)) = 0) :
    ∃ p : Fin (2 * n + 2) → Rat,
      (∀ i : Fin (n + 2), w (edge1 i) = p (vert1 (i + 1)) - p (vert1 i)) ∧
      ∀ i : Fin (n + 2), w (edge2 i) = p (vert2 (i + 1)) - p (vert2 i) := by
  have one : ∀ g : Fin (n + 2) → Rat, fsum g = 0 →
      ∃ a : Fin (n + 2) → Rat, a 0 = 0 ∧ ∀ i, g i = a (i + 1) - a i := by
    intro g hg
    have z : fsum (fun _ : Fin (n + 2) => (0 : Rat)) = fsum g := by
      rw [hg]; have := fsum_mul_left 0 g; simpa using this
    obtain ⟨a, s, a0, hx, hy⟩ := inverse_zero_gauge (m := n + 1) _ _ z
    refine ⟨a, a0, fun i => ?_⟩
    have e1 := congrFun hx i; have e2 := congrFun hy i
    simp only [xs, ys] at e1 e2; grind
  obtain ⟨a, a0, ha⟩ := one _ h1
  obtain ⟨b, b0, hb⟩ := one _ h2
  have o : (0 : Fin (n + 2)) + 1 = 1 := by simp
  have e1 := ha 0; have e2 := hb 0
  have e : edge1 (0 : Fin (n + 2)) = edge2 0 := rfl
  rw [o] at e1 e2; rw [e] at e1
  obtain ⟨p, p1, p2⟩ := glue_vertices a b (a0.trans b0.symm) (by grind)
  exact ⟨p, fun i => by rw [p1, p1]; exact ha i, fun i => by rw [p2, p2]; exact hb i⟩

/-- The multiplicative form: positive edge ratios with product one on both cycles are ratios of
one positive gauge on the whole graph. -/
theorem global_gauge {n : Nat} (w : Fin (2 * n + 3) → Rat) (hw : ∀ e, 0 < w e)
    (h1 : fprod (fun i : Fin (n + 2) => w (edge1 i)) = 1)
    (h2 : fprod (fun i : Fin (n + 2) => w (edge2 i)) = 1) :
    ∃ d : Fin (2 * n + 2) → Rat, (∀ i, 0 < d i) ∧
      (∀ i : Fin (n + 2), w (edge1 i) = d (vert1 (i + 1)) / d (vert1 i)) ∧
      ∀ i : Fin (n + 2), w (edge2 i) = d (vert2 (i + 1)) / d (vert2 i) := by
  have ones : ∀ k : Nat, fprod (fun _ : Fin k => (1 : Rat)) = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [fprod_succ, ih]; grind
  have one : ∀ g : Fin (n + 2) → Rat, (∀ i, 0 < g i) → fprod g = 1 →
      ∃ a : Fin (n + 2) → Rat, a 0 = 1 ∧ (∀ i, 0 < a i) ∧ ∀ i, g i = a (i + 1) / a i := by
    intro g hg hp
    obtain ⟨a, s, a0, pa, -, hf, hr⟩ := multiplicative_inverse (m := n + 1) g (fun _ => 1) hg
      (fun _ => by decide) (by rw [hp, ones])
    refine ⟨a, a0, pa, fun i => ?_⟩
    have := hr i
    have p := pa (i + 1)
    have e : s i = a (i + 1) := by
      have := Rat.div_mul_cancel (a := s i) (b := a (i + 1)) (by grind); grind
    rw [hf i, e]
  obtain ⟨a, a0, pa, ha⟩ := one _ (fun i => hw _) h1
  obtain ⟨b, b0, pb, hb⟩ := one _ (fun i => hw _) h2
  have o : (0 : Fin (n + 2)) + 1 = 1 := by simp
  have e1 := ha 0; have e2 := hb 0
  have e : edge1 (0 : Fin (n + 2)) = edge2 0 := rfl
  rw [o, a0] at e1; rw [o, b0] at e2; rw [e] at e1
  have d1 : ∀ x : Rat, x / 1 = x := fun x => by grind
  rw [d1] at e1 e2
  obtain ⟨d, h1, h2⟩ := glue_vertices a b (a0.trans b0.symm) (e1.symm.trans e2)
  refine ⟨d, fun j => ?_, fun i => by rw [h1, h1]; exact ha i, fun i => by rw [h2, h2]; exact hb i⟩
  by_cases h : j.val < n + 2
  · have := h1 ⟨j.val, h⟩
    have e : vert1 (n := n) ⟨j.val, h⟩ = j := rfl
    rw [e] at this; rw [this]; exact pa _
  · have := h2 ⟨j.val - n, by omega⟩
    have e : vert2 (n := n) ⟨j.val - n, by omega⟩ = j := by
      ext; simp only [vert2]; split <;> omega
    rw [e] at this; rw [this]; exact pb _

/-- At one common shift `l`, the mixture is balanced on both cycles exactly when its edge
differences are a gradient on the whole graph. The local permutations may differ. -/
theorem simultaneous_balance_iff {n : Nat} (v : Net n) (l : Rat) :
    (gap (List.ofFn v.first.x) (List.ofFn v.first.y) l = 0 ∧
      gap (List.ofFn v.second.x) (List.ofFn v.second.y) l = 0) ↔
    ∃ p : Fin (2 * n + 2) → Rat,
      (∀ i : Fin (n + 2), hinge (l + v.first.x i) - hinge (l + v.first.y i) =
        p (vert1 (i + 1)) - p (vert1 i)) ∧
      ∀ i : Fin (n + 2), hinge (l + v.second.x i) - hinge (l + v.second.y i) =
        p (vert2 (i + 1)) - p (vert2 i) := by
  have g : ∀ x y : Fin (n + 2) → Rat, gap (List.ofFn x) (List.ofFn y) l =
      fsum fun i => hinge (l + x i) - hinge (l + y i) := fun x y => by
    rw [fsum_sub]; simp only [gap, fsum_eq, ofFn_eq_map, List.map_map, Function.comp_def]
  rw [g, g]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨w, w1, w2⟩ := glue_edges (fun i => hinge (l + v.first.x i) - hinge (l + v.first.y i))
      (fun i => hinge (l + v.second.x i) - hinge (l + v.second.y i)) rfl
    obtain ⟨p, p1, p2⟩ := global_potential w (by rw [fsum_congr w1]; exact h1)
      (by rw [fsum_congr w2]; exact h2)
    exact ⟨p, fun i => by rw [← p1, w1], fun i => by rw [← p2, w2]⟩
  · rintro ⟨p, p1, p2⟩
    have r1 := fsum_rotate (m := n + 1) fun i => p (vert1 i)
    have r2 := fsum_rotate (m := n + 1) fun i => p (vert2 i)
    constructor
    · rw [fsum_congr p1, fsum_sub]; rw [r1]; grind
    · rw [fsum_congr p2, fsum_sub]; rw [r2]; grind

/-! ## Different matchings on the two cycles -/

instance {m : Nat} (p : Sym (m + 1)) (v : Raw m) : Decidable (Stratum p v) :=
  inferInstanceAs (Decidable (∀ _, _ = _))

/-- Diamond data on which each triangle has exactly one matching, and the two differ. -/
def diamondData : Net 1 :=
  Sum.elim (fun i => [0, 1, 2, 0][i]) fun i => [0, 0, 0, 0, 2][i]

/-- Domino data on which each square has exactly one matching, and the two differ. -/
def dominoData : Net 2 :=
  Sum.elim (fun i => [0, 1, 2, 3, 0, 0][i]) fun i => [0, 0, 0, 0, 0, 2, 3][i]

theorem diamond_matchings_differ :
    ((allPerms 3).filter fun p => Stratum (m := 2) p diamondData.first).map Sym.code = [[2, 0, 1]] ∧
    ((allPerms 3).filter fun p => Stratum (m := 2) p diamondData.second).map Sym.code =
      [[1, 0, 2]] := by
  constructor <;> decide +kernel

theorem domino_matchings_differ :
    ((allPerms 4).filter fun p => Stratum (m := 3) p dominoData.first).map Sym.code =
      [[3, 0, 1, 2]] ∧
    ((allPerms 4).filter fun p => Stratum (m := 3) p dominoData.second).map Sym.code =
      [[1, 0, 2, 3]] := by
  constructor <;> decide +kernel

/-- Even so, both cycles are balanced at every shift, so the whole graph has a potential. -/
theorem different_matchings_coexist (l : Rat) :
    (∃ p : Fin 4 → Rat,
      (∀ i : Fin 3, hinge (l + diamondData.first.x i) - hinge (l + diamondData.first.y i) =
        p (vert1 (n := 1) (i + 1)) - p (vert1 (n := 1) i)) ∧
      ∀ i : Fin 3, hinge (l + diamondData.second.x i) - hinge (l + diamondData.second.y i) =
        p (vert2 (n := 1) (i + 1)) - p (vert2 (n := 1) i)) ∧
    ∃ p : Fin 6 → Rat,
      (∀ i : Fin 4, hinge (l + dominoData.first.x i) - hinge (l + dominoData.first.y i) =
        p (vert1 (n := 2) (i + 1)) - p (vert1 (n := 2) i)) ∧
      ∀ i : Fin 4, hinge (l + dominoData.second.x i) - hinge (l + dominoData.second.y i) =
        p (vert2 (n := 2) (i + 1)) - p (vert2 (n := 2) i) := by
  have ok : ∀ {m : Nat} (v : Raw m), (List.ofFn v.x).Perm (List.ofFn v.y) →
      gap (List.ofFn v.x) (List.ofFn v.y) l = 0 := fun v h => (gap_all_iff_perm _ _).mpr h l
  exact ⟨(simultaneous_balance_iff diamondData l).mp
      ⟨ok _ (by decide +kernel), ok _ (by decide +kernel)⟩,
    (simultaneous_balance_iff dominoData l).mp
      ⟨ok _ (by decide +kernel), ok _ (by decide +kernel)⟩⟩

end GrandBraid
