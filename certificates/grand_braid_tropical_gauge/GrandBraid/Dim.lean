import GrandBraid.CycleData

/-!
# Permutations of `Fin k` and dimension of rational solution spaces

Both notions are defined here from scratch. `HasDim S d` says that `d` linear functionals identify
`S` with `ℚ^d`. The number `d` is unique when `S` is a linear space (`HasDim.unique`).
-/

namespace GrandBraid

/-! ## Permutations -/

/-- A permutation of `Fin k` with its inverse. -/
structure Sym (k : Nat) where
  to : Fin k → Fin k
  inv : Fin k → Fin k
  left : ∀ i, inv (to i) = i
  right : ∀ i, to (inv i) = i

theorem Sym.ext' {k : Nat} {p r : Sym k} (h : ∀ i, p.to i = r.to i) : p = r := by
  have h1 : p.to = r.to := funext h
  have h2 : p.inv = r.inv := funext fun i => by
    have := r.left (p.inv i); rw [← h, p.right] at this; exact this.symm
  cases p; cases r; simp only at h1 h2; subst h1; subst h2; rfl

instance {k : Nat} : DecidableEq (Sym k) := fun p r =>
  if h : ∀ i, p.to i = r.to i then isTrue (Sym.ext' h) else isFalse fun e => h fun _ => by rw [e]

theorem Sym.inj {k : Nat} (p : Sym k) {i j : Fin k} (h : p.to i = p.to j) : i = j := by
  rw [← p.left i, h, p.left]

/-- The increasing map that misses `j`. -/
def skip {k : Nat} (j : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if i.val < j.val then i.castSucc else i.succ

/-- The left inverse of `skip j`. -/
def unskip {k : Nat} (j v : Fin (k + 1)) (h : v ≠ j) : Fin k :=
  if l : v.val < j.val then ⟨v.val, by omega⟩ else ⟨v.val - 1, by
    have : v.val ≠ j.val := fun e => h (Fin.ext e)
    omega⟩

theorem skip_val {k : Nat} (j : Fin (k + 1)) (i : Fin k) :
    (skip j i).val = if i.val < j.val then i.val else i.val + 1 := by
  unfold skip; split <;> rfl

theorem unskip_val {k : Nat} (j v : Fin (k + 1)) (h : v ≠ j) :
    (unskip j v h).val = if v.val < j.val then v.val else v.val - 1 := by
  unfold unskip; split <;> rfl

theorem skip_ne {k : Nat} (j : Fin (k + 1)) (i : Fin k) : skip j i ≠ j := by
  intro h; have := congrArg Fin.val h; rw [skip_val] at this; split at this <;> omega

theorem unskip_skip {k : Nat} (j : Fin (k + 1)) (i : Fin k) (h : skip j i ≠ j) :
    unskip j (skip j i) h = i := by
  ext; rw [unskip_val, skip_val]; split <;> (try split) <;> omega

theorem skip_unskip {k : Nat} (j v : Fin (k + 1)) (h : v ≠ j) : skip j (unskip j v h) = v := by
  have : v.val ≠ j.val := fun e => h (Fin.ext e)
  ext; rw [skip_val, unskip_val]; split <;> (try split) <;> omega

theorem skip_inj {k : Nat} (j : Fin (k + 1)) {a b : Fin k} (h : skip j a = skip j b) : a = b := by
  have ha := unskip_skip j a (skip_ne j a)
  have hb := unskip_skip j b (skip_ne j b)
  rw [← ha, ← hb]; congr 1

/-- Send `0` to `j` and the rest through `s`. -/
def Sym.extend {k : Nat} (j : Fin (k + 1)) (s : Sym k) : Sym (k + 1) where
  to := Fin.cases j fun i => skip j (s.to i)
  inv v := if h : v = j then 0 else (s.inv (unskip j v h)).succ
  left i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp only [Fin.cases_succ, skip_ne, dite_false, unskip_skip, s.left]
  right v := by
    by_cases h : v = j
    · simp [h]
    · simp only [h, dite_false, Fin.cases_succ, s.right, skip_unskip]

/-- Every permutation, listed once. -/
def allPerms : (k : Nat) → List (Sym k)
  | 0 => [⟨id, id, fun _ => rfl, fun _ => rfl⟩]
  | k + 1 => (List.finRange (k + 1)).flatMap fun j => (allPerms k).map (Sym.extend j)

/-- `k!` -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

theorem length_allPerms (k : Nat) : (allPerms k).length = fact k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : ∀ l : List (Fin (k + 1)),
        (l.flatMap fun j => (allPerms k).map (Sym.extend j)).length = l.length * fact k := by
      intro l
      induction l with
      | nil => simp
      | cons a l il => simp [ih, il, Nat.add_mul]; omega
    simp only [allPerms, this, List.length_finRange, fact]

theorem mem_allPerms : ∀ {k : Nat} (p : Sym k), p ∈ allPerms k
  | 0, p => by
    have : p = ⟨id, id, fun _ => rfl, fun _ => rfl⟩ := Sym.ext' fun i => i.elim0
    simp [allPerms, this]
  | k + 1, p => by
    have ne : ∀ i : Fin k, p.to i.succ ≠ p.to 0 := fun i h =>
      absurd (p.inj h) (Fin.succ_ne_zero i)
    have ne' : ∀ i : Fin k, p.inv (skip (p.to 0) i) ≠ 0 := fun i h => by
      have := p.right (skip (p.to 0) i); rw [h] at this; exact skip_ne _ _ this.symm
    let s : Sym k :=
      { to := fun i => unskip (p.to 0) (p.to i.succ) (ne i)
        inv := fun i => (p.inv (skip (p.to 0) i)).pred (ne' i)
        left := fun i => by simp only [skip_unskip, p.left, Fin.pred_succ]
        right := fun i => by
          have : ((p.inv (skip (p.to 0) i)).pred (ne' i)).succ = p.inv (skip (p.to 0) i) :=
            Fin.succ_pred _ _
          simp only [this, p.right, unskip_skip] }
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    refine ⟨p.to 0, List.mem_finRange _, s, mem_allPerms s, Sym.ext' fun i => ?_⟩
    refine Fin.cases rfl (fun i => ?_) i
    simp only [Sym.extend, Fin.cases_succ, s, skip_unskip]

theorem nodup_allPerms : ∀ k : Nat, (allPerms k).Nodup
  | 0 => by simp [allPerms]
  | k + 1 => by
    have ih := nodup_allPerms k
    have e0 : ∀ (j : Fin (k + 1)) (s : Sym k), (Sym.extend j s).to 0 = j := fun _ _ => rfl
    have inj : ∀ (j : Fin (k + 1)) (s t : Sym k), Sym.extend j s = Sym.extend j t → s = t := by
      intro j s t h
      refine Sym.ext' fun i => ?_
      have : (Sym.extend j s).to i.succ = (Sym.extend j t).to i.succ := by rw [h]
      simp only [Sym.extend, Fin.cases_succ] at this
      exact skip_inj j this
    simp only [allPerms]
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · exact List.Pairwise.map _ (fun a b hab h => hab (inj j a b h)) ih
    · refine List.Pairwise.imp ?_ (List.nodup_finRange (k + 1))
      intro a b hab x hx y hy e
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
      exact hab (by rw [← e0 a s, e, e0])

theorem finRange_skip {k : Nat} (j : Fin (k + 1)) :
    (List.finRange (k + 1)).Perm (j :: (List.finRange k).map (skip j)) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ?_).mpr fun a => ?_
  · refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro h; obtain ⟨i, -, e⟩ := List.mem_map.mp h; exact skip_ne j i e
    · exact List.Pairwise.map _ (fun a b hab h => hab (skip_inj j h)) (List.nodup_finRange k)
  · refine ⟨fun _ => ?_, fun _ => List.mem_finRange a⟩
    by_cases h : a = j
    · simp [h]
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨unskip j a h, List.mem_finRange _,
        skip_unskip j a h⟩)

/-- Reading a list through a permutation rearranges it. -/
theorem ofFn_sym_perm {α : Type} {k : Nat} (y : Fin k → α) (p : Sym k) :
    (List.ofFn fun i => y (p.to i)).Perm (List.ofFn y) := by
  have h : ((List.finRange k).map p.to).Perm (List.finRange k) := by
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).mpr fun a => ?_
    · exact List.Pairwise.map _ (fun a b hab h => hab (p.inj h)) (List.nodup_finRange k)
    · exact ⟨fun _ => List.mem_finRange a, fun _ =>
        List.mem_map.mpr ⟨p.inv a, List.mem_finRange _, p.right a⟩⟩
  have := h.map y
  simpa [ofFn_eq_map, List.map_map, Function.comp_def] using this

/-- Two lists indexed by `Fin k` are rearrangements exactly when a permutation of the index set
matches them. -/
theorem ofFn_perm_iff {α : Type} [DecidableEq α] {k : Nat} (x y : Fin k → α) :
    (List.ofFn x).Perm (List.ofFn y) ↔ ∃ p : Sym k, ∀ i, x i = y (p.to i) := by
  constructor
  · intro h
    induction k with
    | zero => exact ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩, fun i => i.elim0⟩
    | succ k ih =>
      have hm : x 0 ∈ List.ofFn y := h.mem_iff.mp (List.mem_ofFn.mpr ⟨0, rfl⟩)
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
      have hy := (finRange_skip j).map y
      rw [← ofFn_eq_map, List.map_cons, List.map_map, ← ofFn_eq_map, hj] at hy
      have hx := h.trans hy
      rw [List.ofFn_succ] at hx
      obtain ⟨s, hs⟩ := ih _ _ hx.cons_inv
      refine ⟨Sym.extend j s, fun i => ?_⟩
      refine Fin.cases hj.symm (fun i => ?_) i
      exact hs i
  · rintro ⟨p, h⟩
    rw [funext h]; exact ofFn_sym_perm y p

/-! ## Linear functionals and dimension -/

/-- A linear functional on rational coordinate vectors. -/
structure Linear {ι : Type} (f : (ι → Rat) → Rat) : Prop where
  add : ∀ u v, f (fun i => u i + v i) = f u + f v
  smul : ∀ c u, f (fun i => c * u i) = c * f u

/-- A linear subspace. -/
structure Subspace {ι : Type} (S : (ι → Rat) → Prop) : Prop where
  add : ∀ u v, S u → S v → S fun i => u i + v i
  smul : ∀ c u, S u → S fun i => c * u i

/-- `d` linear functionals identify `S` with `ℚ^d`. -/
def HasDim {ι : Type} (S : (ι → Rat) → Prop) (d : Nat) : Prop :=
  ∃ f : Fin d → (ι → Rat) → Rat, (∀ j, Linear (f j)) ∧
    (∀ u v, S u → S v → (∀ j, f j u = f j v) → u = v) ∧
    ∀ c : Fin d → Rat, ∃ v, S v ∧ ∀ j, f j v = c j

/-- The functionals may be indexed by a duplicate-free list. -/
theorem HasDim.of_list {ι κ : Type} [DecidableEq κ] {S : (ι → Rat) → Prop}
    (J : List κ) (hJ : J.Nodup) (f : κ → (ι → Rat) → Rat) (hf : ∀ j, Linear (f j))
    (inj : ∀ u v, S u → S v → (∀ j ∈ J, f j u = f j v) → u = v)
    (surj : ∀ c : κ → Rat, ∃ v, S v ∧ ∀ j ∈ J, f j v = c j) : HasDim S J.length := by
  refine ⟨fun j => f J[j], fun j => hf _, fun u v hu hv h => inj u v hu hv fun j hj => ?_,
    fun c => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj; exact h ⟨i, hi⟩
  · obtain ⟨v, hv, h⟩ := surj fun k => if h : J.idxOf k < J.length then c ⟨J.idxOf k, h⟩ else 0
    refine ⟨v, hv, fun j => ?_⟩
    have e : J.idxOf J[j.val] = j.val := hJ.idxOf_getElem j.val j.isLt
    show f J[j.val] v = c j
    rw [h _ (List.getElem_mem j.isLt), dite_eq_left (by rw [e]; exact j.isLt)]
    congr 1; ext; exact e

theorem Linear.zero {ι : Type} {f : (ι → Rat) → Rat} (h : Linear f) : f (fun _ => 0) = 0 := by
  have := h.smul 0 fun _ => 0
  simpa using this

/-- Fewer functionals than coordinates have a common nonzero kernel vector. -/
theorem exists_kernel : ∀ (a b : Nat), a < b → ∀ f : Fin a → (Fin b → Rat) → Rat,
    (∀ j, Linear (f j)) → ∃ c : Fin b → Rat, (∃ i, c i ≠ 0) ∧ ∀ j, f j c = 0
  | 0, b + 1, _, _, _ => ⟨fun _ => 1, ⟨0, (by decide : (1 : Rat) ≠ 0)⟩, fun j => j.elim0⟩
  | a + 1, b + 1, h, f, hf => by
    by_cases z : ∀ c, f 0 c = 0
    · obtain ⟨c, hc, hk⟩ := exists_kernel a (b + 1) (by omega) (fun j => f j.succ)
        fun j => hf _
      exact ⟨c, hc, fun j => Fin.cases (z c) hk j⟩
    · obtain ⟨w, hw⟩ := Classical.not_forall.mp z
      have : ∃ i, w i ≠ 0 := by
        refine Classical.byContradiction fun k => hw ?_
        have : w = fun _ => 0 := funext fun i => Classical.byContradiction fun e => k ⟨i, e⟩
        rw [this]; exact (hf 0).zero
      obtain ⟨i, hi⟩ := this
      let ins : (Fin b → Rat) → Fin (b + 1) → Rat := fun c v =>
        if e : v = i then 0 else c (unskip i v e)
      have ins_add : ∀ u v, ins (fun i => u i + v i) = fun k => ins u k + ins v k := fun u v =>
        funext fun k => by by_cases e : k = i <;> simp [ins, e]; grind
      have ins_smul : ∀ c u, ins (fun i => c * u i) = fun k => c * ins u k := fun c u =>
        funext fun k => by by_cases e : k = i <;> simp [ins, e]
      let P : (Fin b → Rat) → Fin (b + 1) → Rat := fun c k =>
        ins c k + (-(f 0 (ins c) / f 0 w)) * w k
      have fP : ∀ (g : (Fin (b + 1) → Rat) → Rat), Linear g → ∀ c,
          g (P c) = g (ins c) + (-(f 0 (ins c) / f 0 w)) * g w := fun g hg c => by
        have := hg.add (ins c) fun k => (-(f 0 (ins c) / f 0 w)) * w k
        rw [hg.smul] at this; exact this
      obtain ⟨c, ⟨m, hm⟩, hk⟩ := exists_kernel a b (by omega) (fun j c => f j.succ (P c))
        fun j => by
          constructor
          · intro u v
            simp only [fP _ (hf _), ins_add, (hf _).add, Rat.div_def]; grind
          · intro c u
            simp only [fP _ (hf _), ins_smul, (hf _).smul, Rat.div_def]; grind
      refine ⟨P c, ?_, fun j => Fin.cases ?_ hk j⟩
      · refine Classical.byContradiction fun k => ?_
        have zero : ∀ v, P c v = 0 := fun v => Classical.byContradiction fun e => k ⟨v, e⟩
        have h1 := zero i
        have h2 := zero (skip i m)
        simp only [P, ins, dite_true, skip_ne, dite_false, unskip_skip] at h1 h2
        generalize -(f 0 _ / f 0 w) = t at h1 h2
        have : t * w i = 0 := by grind
        rcases Rat.mul_eq_zero.mp this with e | e
        · subst e; grind
        · exact hi e
      · rw [fP _ (hf 0)]
        have := Rat.div_mul_cancel (a := f 0 (ins c)) hw
        grind

/-- The dimension of a linear space is well defined. -/
theorem HasDim.unique {ι : Type} {S : (ι → Rat) → Prop} (hS : Subspace S) {a b : Nat}
    (ha : HasDim S a) (hb : HasDim S b) : a = b := by
  have main : ∀ {a b : Nat}, HasDim S a → HasDim S b → ¬ a < b := by
    intro a b ⟨f, f1, f2, _⟩ ⟨g, g1, g2, g3⟩ hlt
    let s : (Fin b → Rat) → ι → Rat := fun c => Classical.choose (g3 c)
    have sS : ∀ c, S (s c) := fun c => (Classical.choose_spec (g3 c)).1
    have sg : ∀ c j, g j (s c) = c j := fun c => (Classical.choose_spec (g3 c)).2
    have s_add : ∀ u v, s (fun i => u i + v i) = fun i => s u i + s v i := fun u v =>
      g2 _ _ (sS _) (hS.add _ _ (sS u) (sS v)) fun j => by rw [sg, (g1 j).add, sg, sg]
    have s_smul : ∀ c u, s (fun i => c * u i) = fun i => c * s u i := fun c u =>
      g2 _ _ (sS _) (hS.smul _ _ (sS u)) fun j => by rw [sg, (g1 j).smul, sg]
    obtain ⟨c, ⟨i, hi⟩, hk⟩ := exists_kernel a b hlt (fun j c => f j (s c)) fun j =>
      ⟨fun u v => by rw [s_add, (f1 j).add], fun c u => by rw [s_smul, (f1 j).smul]⟩
    have z : S fun _ => 0 := by have := hS.smul 0 _ (sS c); simpa using this
    have : s c = fun _ => 0 := f2 _ _ (sS c) z fun j => by rw [hk j, (f1 j).zero]
    have e := sg c i
    rw [this, (g1 i).zero] at e; exact hi e.symm
  have h1 := main ha hb; have h2 := main hb ha; omega

/-- Coordinates on two finite index sets span a space of the expected dimension. -/
theorem ambient_dim (a b : Nat) : HasDim (ι := Fin a ⊕ Fin b) (fun _ => True) (a + b) := by
  have nd : ((List.finRange a).map Sum.inl ++ (List.finRange b).map Sum.inr :
      List (Fin a ⊕ Fin b)).Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map _ (fun _ _ h e => h (Sum.inl.inj e)) (List.nodup_finRange a)
    · exact List.Pairwise.map _ (fun _ _ h e => h (Sum.inr.inj e)) (List.nodup_finRange b)
    · intro x hx y hy e
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
      simp at e
  have := HasDim.of_list (S := fun _ : (Fin a ⊕ Fin b) → Rat => True) _ nd (fun j v => v j)
    (fun j => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun u v _ _ h => funext fun j => h j (by cases j <;> simp [List.mem_finRange]))
    (fun c => ⟨c, trivial, fun _ _ => rfl⟩)
  simpa using this

end GrandBraid
