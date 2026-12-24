import HallGrassmannian.CoreRatMatrix

/-!
# Hall's condition gives a routing

Every row `i` holds mass `a i` and every column `j` accepts mass `b j`. Weak Hall says that no set
of rows holds more than its neighbourhood accepts. This file proves that weak Hall is enough to
send all mass along observed cells. The proof reserves mass on one cell until a vertex is used up or
a set becomes tight, and then splits the problem along the tight set.
-/

namespace HallGrassmannian

section
variable {m n : Nat}

/-- Total mass of `a` on a set. -/
def massOn (a : Vec n) (S : Sel n) : Rat := ∑ i, res S a i

/-- No set of rows holds more mass than its neighbourhood accepts. -/
def WeakHall (Ω : Mask m n) (a : Vec m) (b : Vec n) : Prop :=
  ∀ S, massOn a S ≤ massOn b (nbhd Ω S)

/-- Nonnegative flow on observed cells with row totals `a` and column totals `b`. -/
structure Routing (Ω : Mask m n) (a : Vec m) (b : Vec n) (Z : Mat m n) : Prop where
  nonneg : ∀ i j, 0 ≤ Z i j
  supp : Supported Ω Z
  row : ∀ i, ∑ j, Z i j = a i
  col : ∀ j, ∑ i, Z i j = b j

/-- All sets, as a list. -/
def allSel : (n : Nat) → List (Sel n)
  | 0 => [fun _ => false]
  | n + 1 => (allSel n).flatMap fun S => [Fin.cases true S, Fin.cases false S]

theorem mem_allSel : {n : Nat} → (S : Sel n) → S ∈ allSel n
  | 0, S => by
    have : S = fun _ => false := funext fun i => i.elim0
    simp [allSel, this]
  | n + 1, S => by
    simp only [allSel, List.mem_flatMap]
    refine ⟨fun i => S i.succ, mem_allSel _, ?_⟩
    have : S = Fin.cases (S 0) (fun i => S i.succ) := by
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [this]
    cases S 0 <;> simp

/-- Checking a decidable statement on the list of all sets proves it for every set. -/
theorem forall_sel_of_all {p : Sel n → Bool} (h : (allSel n).all p = true) (S : Sel n) :
    p S = true := List.all_eq_true.1 h S (mem_allSel S)

/-- Number of positive entries. -/
def posCount (a : Vec n) : Nat := (List.finRange n).countP fun i => decide (0 < a i)

theorem countP_le_of {α : Type _} {p q : α → Bool} (h : ∀ x, p x = true → q x = true)
    (l : List α) : l.countP p ≤ l.countP q := List.countP_mono_left fun x _ hx => h x hx

theorem countP_lt_of {α : Type _} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) {a : α}
    (hq : q a = true) (hp : p a = false) : ∀ {l : List α}, a ∈ l → l.countP p < l.countP q
  | b :: l, ha => by
    have h1 := countP_le_of h l
    rcases List.mem_cons.1 ha with rfl | ha
    · simp only [List.countP_cons, hq, hp]; simp; omega
    · have := countP_lt_of h hq hp ha
      simp only [List.countP_cons]
      cases hb : p b
      · simp; omega
      · simp [h b hb]; omega

theorem posCount_le {a a' : Vec n} (h : ∀ i, 0 < a' i → 0 < a i) : posCount a' ≤ posCount a :=
  countP_le_of (fun i hi => by simpa using h i (by simpa using hi)) _

theorem posCount_lt {a a' : Vec n} (h : ∀ i, 0 < a' i → 0 < a i) {i : Fin n} (hi : 0 < a i)
    (hi' : ¬ 0 < a' i) : posCount a' < posCount a :=
  countP_lt_of (fun i hi => by simpa using h i (by simpa using hi)) (by simpa using hi)
    (by simpa using hi') (mem_fin i)

theorem massOn_mono {b : Vec n} (hb : ∀ j, 0 ≤ b j) {S T : Sel n}
    (h : ∀ j, S j = true → T j = true) : massOn b S ≤ massOn b T :=
  fsum_le fun j => by
    simp only [res_apply]
    by_cases hS : S j = true
    · simp [hS, h j hS]
    · by_cases hT : T j = true <;> simp [hS, hT, hb j]

theorem exists_pos_of_massOn {b : Vec n} {S : Sel n} (h : 0 < massOn b S) :
    ∃ j, S j = true ∧ 0 < b j := by
  obtain ⟨j, hj⟩ := exists_ne_of_fsum_pos h
  refine ⟨j, ?_⟩
  simp only [res_apply] at hj
  by_cases hS : S j = true
  · exact ⟨hS, by simpa [hS] using hj⟩
  · simp [hS] at hj

theorem massOn_res (a : Vec n) (S R : Sel n) :
    massOn (res S a) R = massOn a fun i => S i && R i :=
  fsum_congr fun i => by simp only [res_apply]; cases S i <;> cases R i <;> simp

theorem massOn_union (a : Vec n) (S R : Sel n) :
    massOn a (fun i => S i || R i) = massOn a S + massOn (res (compl S) a) R := by
  unfold massOn; rw [← sum_add]
  refine fsum_congr fun i => ?_
  simp only [res_apply, compl]; by_cases h1 : S i = true <;> by_cases h2 : R i = true <;> simp [h1, h2] <;> grind

theorem nbhd_union (Ω : Mask m n) (S R : Sel m) (j : Fin n) :
    nbhd Ω (fun i => S i || R i) j = (nbhd Ω S j || nbhd Ω R j) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, nbhd_iff, nbhd_iff, nbhd_iff]
  constructor
  · rintro ⟨i, hi, ho⟩
    rcases Bool.or_eq_true_iff.1 hi with h | h
    · exact .inl ⟨i, h, ho⟩
    · exact .inr ⟨i, h, ho⟩
  · rintro (⟨i, hi, ho⟩ | ⟨i, hi, ho⟩) <;> exact ⟨i, by simp [hi], ho⟩

/-- Remove `t` from one entry. -/
def drop (a : Vec n) (i : Fin n) (t : Rat) : Vec n := fun x => a x - if x = i then t else 0

theorem massOn_drop (a : Vec n) (i : Fin n) (t : Rat) (S : Sel n) :
    massOn (drop a i t) S = massOn a S - if S i then t else 0 := by
  have : massOn a S - (if S i then t else 0) =
      ∑ x, (res S a x - if x = i then (if S x then t else 0) else 0) := by
    rw [sum_sub, fsum_single i fun x => if S x then t else 0]; rfl
  rw [this]
  refine fsum_congr fun x => ?_
  simp only [res_apply, drop]
  by_cases hS : S x = true <;> by_cases hx : x = i <;> simp [hS, hx] <;> grind

theorem drop_nonneg {a : Vec n} (ha : ∀ i, 0 ≤ a i) {i : Fin n} {t : Rat} (ht : t ≤ a i)
    (x : Fin n) : 0 ≤ drop a i t x := by
  have := ha x
  simp only [drop]; split
  · next h => subst h; grind
  · grind

theorem drop_pos_imp {a : Vec n} {i : Fin n} {t : Rat} (ht : 0 ≤ t) (x : Fin n)
    (h : 0 < drop a i t x) : 0 < a x := by simp only [drop] at h; split at h <;> grind

/-- Flow on observed cells that sends all of `a` and fills no column beyond `b`. -/
def SubRouting (Ω : Mask m n) (a : Vec m) (b : Vec n) (Z : Mat m n) : Prop :=
  (∀ i j, 0 ≤ Z i j) ∧ Supported Ω Z ∧ (∀ i, ∑ j, Z i j = a i) ∧ ∀ j, ∑ i, Z i j ≤ b j

theorem SubRouting.lift {Ω : Mask m n} {a : Vec m} {b : Vec n} {Z : Mat m n} {i : Fin m}
    {j : Fin n} {t : Rat} (ht : 0 ≤ t) (ho : Ω i j = true)
    (h : SubRouting Ω (drop a i t) (drop b j t) Z) : ∃ Z', SubRouting Ω a b Z' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x y => Z x y + if x = i then (if y = j then t else 0) else 0, ?_, ?_, ?_, ?_⟩
  · intro x y; have := h1 x y; simp only; split <;> (try split) <;> grind
  · intro x y hxy
    simp only; rw [h2 x y hxy]
    split
    · split
      · next e1 e2 => subst e1; subst e2; rw [ho] at hxy; exact Bool.noConfusion hxy
      · grind
    · grind
  · intro x
    rw [sum_add, h3]
    by_cases hx : x = i
    · simp only [hx, ite_true, drop]; rw [fsum_single j fun _ => t]; grind
    · simp only [hx, ite_false, drop]; rw [sum_zero]; grind
  · intro y
    rw [sum_add]
    have := h4 y
    rw [fsum_single i fun _ => if y = j then t else 0]
    simp only [drop] at this; split at this <;> simp_all <;> grind

theorem SubRouting.join {Ω : Mask m n} {a : Vec m} {b : Vec n} {S : Sel m} {T : Sel n}
    {Z Z' : Mat m n} (h : SubRouting Ω (res S a) (res T b) Z)
    (h' : SubRouting Ω (res (compl S) a) (res (compl T) b) Z') : SubRouting Ω a b (Z + Z') := by
  refine ⟨fun i j => ?_, fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
  · have := h.1 i j; have := h'.1 i j; simp only [madd_apply, add_apply]; grind
  · simp only [madd_apply, add_apply]; rw [h.2.1 i j hij, h'.2.1 i j hij]; grind
  · simp only [madd_apply, add_apply]; rw [sum_add, h.2.2.1 i, h'.2.2.1 i, res_compl]
    simp only [sub_apply]; grind
  · simp only [madd_apply, add_apply]; rw [sum_add]
    have h1 := h.2.2.2 j; have h2 := h'.2.2.2 j
    rw [res_compl] at h2; simp only [sub_apply] at h2; grind

theorem WeakHall.drop {Ω : Mask m n} {a : Vec m} {b : Vec n} (h : WeakHall Ω a b) {i : Fin m}
    {j : Fin n} {t : Rat} (ho : Ω i j = true)
    (hs : ∀ S : Sel m, S i = false → nbhd Ω S j = true → massOn a S + t ≤ massOn b (nbhd Ω S)) :
    WeakHall Ω (drop a i t) (drop b j t) := fun S => by
  rw [massOn_drop, massOn_drop]
  have h1 := h S
  by_cases hi : S i = true
  · have : nbhd Ω S j = true := nbhd_iff.2 ⟨i, hi, ho⟩
    simp only [hi, this, ite_true]; grind
  · by_cases hj : nbhd Ω S j = true
    · have := hs S (by simpa using hi) hj
      simp only [hj, ite_true, hi]; simp; grind
    · simp only [hi, hj]; simp; grind

/-- A tight set splits weak Hall into two smaller instances. -/
theorem WeakHall.split {Ω : Mask m n} {a : Vec m} {b : Vec n} (h : WeakHall Ω a b)
    (hb : ∀ j, 0 ≤ b j) {S : Sel m} (hS : massOn b (nbhd Ω S) ≤ massOn a S) :
    WeakHall Ω (res S a) (res (nbhd Ω S) b) ∧
      WeakHall Ω (res (compl S) a) (res (compl (nbhd Ω S)) b) := by
  constructor
  · intro R
    rw [massOn_res, massOn_res]
    refine Rat.le_trans (h _) (massOn_mono hb fun j hj => ?_)
    obtain ⟨i, hi, ho⟩ := nbhd_iff.1 hj
    have hi := Bool.and_eq_true_iff.1 hi
    exact Bool.and_eq_true_iff.2 ⟨nbhd_iff.2 ⟨i, hi.1, ho⟩, nbhd_iff.2 ⟨i, hi.2, ho⟩⟩
  · intro R
    have h1 := h fun i => S i || R i
    rw [massOn_union, show nbhd Ω (fun i => S i || R i) = fun j => nbhd Ω S j || nbhd Ω R j from
      funext (nbhd_union Ω S R), massOn_union] at h1
    grind

theorem res_pos_imp {c c' : Vec n} (T : Sel n) (h : ∀ y, 0 < c' y → 0 < c y) (y : Fin n)
    (hy : 0 < res T c' y) : 0 < c y := by
  simp only [res_apply] at hy; split at hy
  · exact h y hy
  · exact absurd hy (by simp)

theorem res_nonneg (T : Sel n) {c : Vec n} (h : ∀ y, 0 ≤ c y) (y : Fin n) : 0 ≤ res T c y := by
  simp only [res_apply]; split
  · exact h y
  · exact Rat.le_refl

/-- The inductive step when a set becomes tight. -/
theorem hall_tight {k : Nat} (ih : ∀ {Ω : Mask m n} {a : Vec m} {b : Vec n}, (∀ i, 0 ≤ a i) →
      (∀ j, 0 ≤ b j) → WeakHall Ω a b → posCount a + posCount b ≤ k → ∃ Z, SubRouting Ω a b Z)
    {Ω : Mask m n} {a : Vec m} {b : Vec n} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hk : posCount a + posCount b ≤ k + 1) {x : Fin m} {j : Fin n} {t : Rat} (ht : 0 ≤ t)
    (hi : 0 < a x) (hta : t ≤ a x) (hbj : 0 < b j) (htb : t ≤ b j) (ho : Ω x j = true)
    {S : Sel m} (hSx : S x = false) (hSj : nbhd Ω S j = true)
    (h3 : WeakHall Ω (drop a x t) (drop b j t))
    (hS : massOn (drop b j t) (nbhd Ω S) ≤ massOn (drop a x t) S) : ∃ Z, SubRouting Ω a b Z := by
  have ha' := drop_nonneg ha hta
  have hb' := drop_nonneg hb htb
  obtain ⟨h4, h5⟩ := h3.split hb' hS
  have c1 : posCount (res S (drop a x t)) < posCount a :=
    posCount_lt (res_pos_imp S (drop_pos_imp ht)) hi (by simp [res_apply, hSx])
  have c2 : posCount (res (nbhd Ω S) (drop b j t)) ≤ posCount b :=
    posCount_le (res_pos_imp _ (drop_pos_imp ht))
  have c3 : posCount (res (compl S) (drop a x t)) ≤ posCount a :=
    posCount_le (res_pos_imp _ (drop_pos_imp ht))
  have c4 : posCount (res (compl (nbhd Ω S)) (drop b j t)) < posCount b :=
    posCount_lt (res_pos_imp _ (drop_pos_imp ht)) hbj (by simp [res_apply, compl, hSj])
  obtain ⟨Z, hZ⟩ := ih (res_nonneg _ ha') (res_nonneg _ hb') h4 (by omega)
  obtain ⟨Z', hZ'⟩ := ih (res_nonneg _ ha') (res_nonneg _ hb') h5 (by omega)
  exact (hZ.join hZ').lift ht ho

theorem hall_aux (k : Nat) : ∀ {Ω : Mask m n} {a : Vec m} {b : Vec n}, (∀ i, 0 ≤ a i) →
    (∀ j, 0 ≤ b j) → WeakHall Ω a b → posCount a + posCount b ≤ k → ∃ Z, SubRouting Ω a b Z := by
  induction k with
  | zero =>
    intro Ω a b ha hb _ hk
    refine ⟨fun _ _ => 0, fun _ _ => Rat.le_refl, fun _ _ _ => rfl, fun i => ?_, fun j => ?_⟩
    · rw [sum_zero]
      by_cases h : 0 < a i
      · have := posCount_lt (a := a) (a' := vzero) (fun i hi => absurd hi (by simp)) h (by simp)
        omega
      · have := ha i; grind
    · rw [sum_zero]; exact hb j
  | succ k ih =>
    intro Ω a b ha hb hH hk
    by_cases hp : ∃ i, 0 < a i
    · obtain ⟨i, hi⟩ := hp
      have h1 := hH fun x => decide (x = i)
      have h2 : massOn a (fun x => decide (x = i)) = a i := by
        rw [← fsum_single i a]; exact fsum_congr fun x => by simp [res_apply]
      obtain ⟨j, hj, hbj⟩ := exists_pos_of_massOn (b := b) (S := nbhd Ω fun x => decide (x = i))
        (by grind)
      obtain ⟨x, hx, ho⟩ := nbhd_iff.1 hj
      have hx : x = i := by simpa using hx
      subst hx
      -- sets that lose room when mass is reserved on the cell `(x, j)`
      let L := (allSel m).filter fun S => !S x && nbhd Ω S j
      have hL : ∀ S : Sel m, S x = false → nbhd Ω S j = true → S ∈ L := fun S h1 h2 =>
        List.mem_filter.2 ⟨mem_allSel S, by simp [h1, h2]⟩
      obtain ⟨t₀, ht0, hta, htb, hteq⟩ : ∃ t₀, 0 < t₀ ∧ t₀ ≤ a x ∧ t₀ ≤ b j ∧
          (t₀ = a x ∨ t₀ = b j) := by
        by_cases h : a x ≤ b j
        · exact ⟨a x, hi, Rat.le_refl, h, .inl rfl⟩
        · exact ⟨b j, hbj, by grind, Rat.le_refl, .inr rfl⟩
      by_cases hslack : ∀ S ∈ L, massOn a S + t₀ ≤ massOn b (nbhd Ω S)
      · -- a vertex is used up
        have h3 := hH.drop ho fun S h1 h2 => hslack S (hL S h1 h2)
        have ea := posCount_le (a := a) (a' := drop a x t₀) fun y => drop_pos_imp (Rat.le_of_lt ht0) y
        have eb := posCount_le (a := b) (a' := drop b j t₀) fun y => drop_pos_imp (Rat.le_of_lt ht0) y
        have : posCount (drop a x t₀) + posCount (drop b j t₀) ≤ k := by
          rcases hteq with h | h
          · have := posCount_lt (a := a) (a' := drop a x t₀)
              (fun y => drop_pos_imp (Rat.le_of_lt ht0) y) hi (by simp only [drop]; simp; grind)
            omega
          · have := posCount_lt (a := b) (a' := drop b j t₀)
              (fun y => drop_pos_imp (Rat.le_of_lt ht0) y) hbj (by simp only [drop]; simp; grind)
            omega
        obtain ⟨Z, hZ⟩ := ih (drop_nonneg ha hta) (drop_nonneg hb htb) h3 this
        exact hZ.lift (Rat.le_of_lt ht0) ho
      · -- a set becomes tight
        have hne : L ≠ [] := fun h => hslack (by rw [h]; intro S hS; simp at hS)
        obtain ⟨S, hS, hmin⟩ := exists_min L hne fun S => massOn b (nbhd Ω S) - massOn a S
        have hmin : ∀ R, R ∈ L → massOn b (nbhd Ω S) - massOn a S ≤
          massOn b (nbhd Ω R) - massOn a R := hmin
        obtain ⟨-, hS'⟩ := List.mem_filter.1 hS
        have hSx : S x = false := by
          have := (Bool.and_eq_true_iff.1 hS').1; simpa using this
        have hSj : nbhd Ω S j = true := (Bool.and_eq_true_iff.1 hS').2
        generalize htd : massOn b (nbhd Ω S) - massOn a S = t at hmin
        have ht : 0 ≤ t := by have := hH S; grind
        have htlt : t < t₀ := by
          apply Classical.byContradiction
          intro hn
          exact hslack fun R hR => by have := hmin R hR; grind
        have h3 := hH.drop (t := t) ho fun R h1 h2 => by
          have h4 := hmin R (hL R h1 h2); grind
        exact hall_tight ih ha hb hk ht hi (by grind) hbj (by grind) ho hSx hSj h3 (by
          rw [massOn_drop, massOn_drop]; simp only [hSx, hSj, ite_true]; simp; grind)
    · refine ⟨fun _ _ => 0, fun _ _ => Rat.le_refl, fun _ _ _ => rfl, fun i => ?_, fun j => ?_⟩
      · rw [sum_zero]; have := ha i; have : ¬ 0 < a i := fun h => hp ⟨i, h⟩; grind
      · rw [sum_zero]; exact hb j

theorem total_eq (Z : Mat m n) : ∑ i, ∑ j, Z i j = ∑ j, ∑ i, Z i j := sum_comm _ _ _

/-- **Hall's theorem for masses.** Weak Hall is equivalent to the existence of a routing. -/
theorem weakHall_iff_routing {Ω : Mask m n} {a : Vec m} {b : Vec n} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (htot : ∑ i, a i = ∑ j, b j) :
    WeakHall Ω a b ↔ ∃ Z, Routing Ω a b Z := by
  constructor
  · intro h
    obtain ⟨Z, h1, h2, h3, h4⟩ := hall_aux _ ha hb h (Nat.le_refl _)
    refine ⟨Z, h1, h2, h3, fun j => ?_⟩
    refine sum_eq_forall (l := List.finRange n) (fun j _ => h4 j) ?_ j (mem_fin j)
    rw [← total_eq, fsum_congr h3, htot]; exact Rat.le_refl
  · rintro ⟨Z, hZ⟩ S
    have e1 : massOn a S = ∑ i, ∑ j, res S (fun i => Z i j) i := by
      refine fsum_congr fun i => ?_
      simp only [res_apply]; split
      · rw [hZ.row]
      · rw [sum_zero]
    rw [e1, sum_comm]
    refine fsum_le fun j => ?_
    simp only [res_apply]
    by_cases hj : nbhd Ω S j = true
    · simp only [hj, ite_true, ← hZ.col j]
      exact fsum_le fun i => by have := hZ.nonneg i j; split <;> grind
    · have : ∑ i, (if S i = true then Z i j else 0) = 0 := by
        refine Eq.trans (fsum_congr fun i => ?_) (sum_zero (List.finRange m))
        split
        · next hi => exact hZ.supp i j (nbhd_false.1 (by simpa using hj) i hi)
        · rfl
      rw [this]; simp [hj]

end

end HallGrassmannian
