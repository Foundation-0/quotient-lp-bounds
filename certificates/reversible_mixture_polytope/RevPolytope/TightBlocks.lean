import RevPolytope.HeightWitness

/-!
# Tight sets and rooted choices

Fix `P` in the oriented-subgraph polytope. A set `U` is tight if the larger entries of the pairs
inside `U` add to `|U| - 1`. This file proves that every tight set admits, for each of its ports
(a loop, an arrow leaving `U`, or a mutual pair inside `U`), a choice of one arrow per vertex that
leads to the port and also spans every smaller tight set.

The proof is an induction on `|U|`. A largest proper tight subset and the largest tight subsets
avoiding it are contracted to blocks. A counting argument on masses shows that some strict arrow
always leaves the part not yet connected to the port. Uncrossing then transfers spanning to all
tight sets that are not inside a block.
-/

namespace RevPolytope

variable {N : Nat}

/-- Orient each pair in the direction of its larger entry, breaking ties upwards. -/
def maxRel (M : Mat N) : Rel N := fun i j =>
  decide (M j i < M i j) || (decide (M i j = M j i) && decide (i < j))

theorem maxRel_iff {M : Mat N} {i j : Fin N} :
    maxRel M i j = true ↔ M j i < M i j ∨ (M i j = M j i ∧ i < j) := by simp [maxRel]

theorem maxRel_oriented (M : Mat N) : Oriented (maxRel M) := by
  intro i j h
  rw [maxRel_iff] at h
  apply Classical.byContradiction
  intro hn
  have hn := maxRel_iff.1 (by simpa using hn)
  rcases h with h | h <;> rcases hn with h' | h'
  · grind
  · grind
  · grind
  · omega

/-- The larger entry of a pair, placed on one of the two arrows. -/
def top (M : Mat N) : Mat N := fun i j => if maxRel M i j then M i j else 0

/-- Total of the larger entries over the pairs inside `U`. -/
def edges (M : Mat N) (U : VSet N) : Rat := ∑ i, ∑ j, if U i && U j then top M i j else 0

theorem edges_eq_score (M : Mat N) (U : VSet N) : edges M U = score (maxRel M) U M :=
  fsum_congr fun i => fsum_congr fun j => by
    unfold top; by_cases h : maxRel M i j = true <;> simp [h]

theorem top_self (M : Mat N) (i : Fin N) : top M i i = 0 := by
  have h : maxRel M i i = false := by
    apply Classical.byContradiction
    intro hn
    rcases maxRel_iff.1 (by simpa using hn) with h | h
    · grind
    · omega
  simp [top, h]

theorem top_add {M : Mat N} {i j : Fin N} (h : i ≠ j) :
    top M i j + top M j i = if M j i ≤ M i j then M i j else M j i := by
  have h1 := maxRel_iff (M := M) (i := i) (j := j)
  have h2 := maxRel_iff (M := M) (i := j) (j := i)
  have h3 : i < j ∨ j < i := by omega
  unfold top
  by_cases ha : maxRel M i j = true <;> by_cases hb : maxRel M j i = true
  · have := maxRel_oriented M i j ha; simp_all
  · simp only [ha, hb]
    have := h1.1 ha
    split <;> grind
  · simp only [ha, hb]
    have := h2.1 hb
    split <;> grind
  · exfalso
    have n1 := fun h => ha (h1.2 h)
    have n2 := fun h => hb (h2.2 h)
    rcases Std.lt_trichotomy (a := M i j) (b := M j i) with h | h | h
    · exact n2 (Or.inl h)
    · rcases h3 with h3 | h3
      · exact n1 (Or.inr ⟨h, h3⟩)
      · exact n2 (Or.inr ⟨h.symm, h3⟩)
    · exact n1 (Or.inl h)

theorem top_nonneg {M : Mat N} (hM : ∀ i j, 0 ≤ M i j) (i j : Fin N) : 0 ≤ top M i j := by
  unfold top; split
  · exact hM i j
  · exact Rat.le_refl

theorem top_le {M : Mat N} (hM : ∀ i j, 0 ≤ M i j) (i j : Fin N) : top M i j ≤ M i j := by
  unfold top; split
  · exact Rat.le_refl
  · exact hM i j

/-! ## Set operations and uncrossing -/

/-- Union. -/
def uni (A B : VSet N) : VSet N := fun i => A i || B i
/-- Intersection. -/
def int (A B : VSet N) : VSet N := fun i => A i && B i
/-- Difference. -/
def dif (A B : VSet N) : VSet N := fun i => A i && !B i

@[simp] theorem uni_iff {A B : VSet N} {i : Fin N} : uni A B i = true ↔ A i = true ∨ B i = true := by
  simp [uni]
@[simp] theorem int_iff {A B : VSet N} {i : Fin N} : int A B i = true ↔ A i = true ∧ B i = true := by
  simp [int]
@[simp] theorem dif_iff {A B : VSet N} {i : Fin N} :
    dif A B i = true ↔ A i = true ∧ ¬ B i = true := by simp [dif]

/-- Inclusion of vertex sets. -/
def Sub (A B : VSet N) : Prop := ∀ i, A i = true → B i = true

/-- Nonemptiness. -/
def Ne' (A : VSet N) : Prop := ∃ i, A i = true

theorem vset_ext {A B : VSet N} (h : ∀ v, A v = true ↔ B v = true) : A = B :=
  funext fun v => Bool.eq_iff_iff.2 (h v)

theorem card_sub {A B : VSet N} (h : Sub A B) : card A ≤ card B := by
  by_cases he : ∃ i, B i = true ∧ A i = false
  · exact Nat.le_of_lt (card_lt h he)
  · have : A = B := funext fun i => by
      have h1 := h i
      by_cases ha : A i = true
      · rw [ha, h1 ha]
      · by_cases hb : B i = true
        · exact absurd ⟨i, hb, by simpa using ha⟩ he
        · simp_all
    rw [this]; exact Nat.le_refl _

theorem eq_of_sub_card {A B : VSet N} (h : Sub A B) (hc : card B ≤ card A) : A = B := by
  funext i
  have h1 := h i
  by_cases ha : A i = true
  · rw [ha, h1 ha]
  · by_cases hb : B i = true
    · have := card_lt h ⟨i, hb, by simpa using ha⟩; omega
    · simp_all

/-- Weight between the two one-sided parts. -/
def crossw (M : Mat N) (A B : VSet N) : Rat :=
  ∑ i, ∑ j, if (dif A B i && dif B A j) || (dif B A i && dif A B j) then top M i j else 0

theorem edges_uncross (M : Mat N) (A B : VSet N) :
    edges M (uni A B) + edges M (int A B) = edges M A + edges M B + crossw M A B := by
  unfold edges crossw
  simp only [← sum_add]
  refine fsum_congr fun i => fsum_congr fun j => ?_
  unfold uni int dif
  cases A i <;> cases A j <;> cases B i <;> cases B j <;> simp <;> grind

theorem card_uncross (A B : VSet N) :
    (card (uni A B) : Rat) + card (int A B) = card A + card B := by
  simp only [card_eq, ← sum_add]
  refine fsum_congr fun i => ?_
  unfold uni int
  cases A i <;> cases B i <;> simp <;> grind

/-- `U` is nonempty and its larger entries add to `|U| - 1`. -/
def Tight (P : Mat N) (U : VSet N) : Prop := Ne' U ∧ edges P U = (card U : Rat) - 1

theorem TN.edges_le {P : Mat N} (h : TN P) {U : VSet N} (hU : Ne' U) :
    edges P U ≤ (card U : Rat) - 1 := by
  rw [edges_eq_score]; exact h.le _ U (maxRel_oriented P) hU

theorem crossw_nonneg {M : Mat N} (hM : ∀ i j, 0 ≤ M i j) (A B : VSet N) : 0 ≤ crossw M A B :=
  fsum_nonneg fun i => fsum_nonneg fun j => by
    split
    · exact top_nonneg hM i j
    · exact Rat.le_refl

/-- Intersecting tight sets have a tight union and intersection, and no weight crosses. -/
theorem Tight.uncross {P : Mat N} (h : TN P) {A B : VSet N} (hA : Tight P A) (hB : Tight P B)
    (hAB : Ne' (int A B)) : Tight P (uni A B) ∧ Tight P (int A B) ∧ crossw P A B = 0 := by
  have hU : Ne' (uni A B) := let ⟨i, hi⟩ := hA.1; ⟨i, by simp [hi]⟩
  have h1 := edges_uncross P A B
  have h2 := card_uncross A B
  have h3 := crossw_nonneg h.stoch.nonneg A B
  have h4 := h.edges_le hU
  have h5 := h.edges_le hAB
  have h6 := hA.2
  have h7 := hB.2
  exact ⟨⟨hU, by grind⟩, ⟨hAB, by grind⟩, by grind⟩

theorem card_single (u : Fin N) : card (fun i => decide (i = u)) = 1 := by
  have : (card (fun i : Fin N => decide (i = u)) : Rat) = 1 := by
    rw [card_eq]
    exact (fsum_congr fun i => by simp).trans (fsum_single u fun _ => (1 : Rat))
  exact_mod_cast this

theorem edges_single (M : Mat N) (u : Fin N) : edges M (fun i => decide (i = u)) = 0 := by
  unfold edges
  refine (fsum_congr fun i => (fsum_congr fun j => ?_).trans (sum_zero _)).trans (sum_zero _)
  by_cases hi : i = u
  · by_cases hj : j = u
    · subst hi; subst hj; simp [top_self]
    · simp [hj]
  · simp [hi]

theorem tight_single (P : Mat N) (u : Fin N) : Tight P (fun i => decide (i = u)) :=
  ⟨⟨u, by simp⟩, by rw [edges_single, card_single]; grind⟩

/-! ## Rooted choices -/

/-- `g` leads every vertex of `U` to the root `i₀` along strictly decreasing heights, and `g i₀ =
j₀`. Every arrow used is strictly larger than its reverse, except on a mutual root pair. -/
structure Rooted (P : Mat N) (U : VSet N) (i₀ j₀ : Fin N) (g : Fin N → Fin N) (h : Fin N → Nat) :
    Prop where
  root : U i₀ = true
  target : g i₀ = j₀
  step : ∀ v, U v = true → v ≠ i₀ → U (g v) = true ∧ h (g v) < h v ∧
    (P (g v) v < P v (g v) ∨ (g v = i₀ ∧ j₀ = v ∧ 0 < P v i₀))
  pair : U j₀ = true → j₀ ≠ i₀ → g j₀ = i₀

/-- A positive loop, a positive arrow leaving `U`, or one direction of a mutual pair in `U`. -/
def Port (P : Mat N) (U : VSet N) (i j : Fin N) : Prop :=
  U i = true ∧ 0 < P i j ∧ (U j = true → j ≠ i → 0 < P j i)

theorem fsum_fsum_congr {f g : Fin N → Fin N → Rat} (h : ∀ i j, f i j = g i j) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j := fsum_congr fun i => fsum_congr (h i)

/-- The number of selected edges depends only on the choices inside the set. -/
theorem edges_det_congr {g g' : Fin N → Fin N} {W : VSet N} (h : ∀ v, W v = true → g v = g' v) :
    edges (det g) W = edges (det g') W := by
  refine fsum_fsum_congr fun i j => ?_
  by_cases hi : W i = true
  · by_cases hj : W j = true
    · have e1 : det g i j = det g' i j := by simp [det, h i hi]
      have e2 : det g j i = det g' j i := by simp [det, h j hj]
      simp [hi, hj, top, maxRel, e1, e2]
    · simp [hj]
  · simp [hi]

theorem count_arrows (g : Fin N → Fin N) (U : VSet N) (i₀ : Fin N) :
    ∑ i, ∑ j, (if U i && U j && decide (i ≠ i₀) && decide (g i = j) then (1 : Rat) else 0) =
      ∑ i, if U i && U (g i) && decide (i ≠ i₀) then 1 else 0 := by
  refine fsum_congr fun i => ?_
  rw [← fsum_single (g i) fun j => if U i && U j && decide (i ≠ i₀) then (1 : Rat) else 0]
  refine fsum_congr fun j => ?_
  by_cases hj : j = g i
  · simp [hj]
  · simp [hj, Ne.symm hj]

theorem card_sub_one {U : VSet N} {i₀ : Fin N} (hi : U i₀ = true) :
    ∑ i, (if U i && decide (i ≠ i₀) then (1 : Rat) else 0) = (card U : Rat) - 1 := by
  have e : (card U : Rat) - 1 =
      ∑ i, ((if U i then (1 : Rat) else 0) - if i = i₀ then 1 else 0) := by
    rw [sum_sub, ← card_eq, fsum_single i₀ fun _ => (1 : Rat)]
  rw [e]
  refine fsum_congr fun i => ?_
  by_cases h : i = i₀
  · simp [h, hi]; grind
  · simp [h]; grind

theorem top_det {g : Fin N → Fin N} {i j : Fin N} (h : i ≠ j) :
    top (det g) i j + top (det g) j i = if g i = j ∨ g j = i then 1 else 0 := by
  rw [top_add h]
  unfold det
  by_cases h1 : g i = j <;> by_cases h2 : g j = i <;> simp [h1, h2] <;> decide

/-- A rooted choice selects exactly `|U| - 1` edges inside `U`. -/
theorem Rooted.spans {P : Mat N} {U : VSet N} {i₀ j₀ : Fin N} {g : Fin N → Fin N}
    {h : Fin N → Nat} (hr : Rooted P U i₀ j₀ g h) : edges (det g) U = (card U : Rat) - 1 := by
  have e : ∑ i, ∑ j, (if U i && U j && decide (i ≠ i₀) && decide (g i = j) then (1 : Rat) else 0) =
      (card U : Rat) - 1 := by
    rw [count_arrows, ← card_sub_one hr.root]
    refine fsum_congr fun i => ?_
    by_cases hi : U i = true
    · by_cases h0 : i = i₀
      · simp [h0]
      · simp [hi, h0, (hr.step i hi h0).1]
    · simp [hi]
  rw [← e]
  unfold edges
  refine fsum_symm_congr fun i j => ?_
  by_cases hi : U i = true
  case neg => simp [hi]
  by_cases hj : U j = true
  case neg => simp [hj]
  by_cases hij : i = j
  · subst hij
    have : ¬ (i ≠ i₀ ∧ g i = i) := fun ⟨h1, h2⟩ => by
      have := (hr.step i hi h1).2.1; rw [h2] at this; omega
    by_cases h1 : i = i₀
    · simp [h1, top_self]
    · have : g i ≠ i := fun h2 => this ⟨h1, h2⟩
      simp [this, top_self]
  · simp only [hi, hj, Bool.and_self, ite_true, Bool.true_and]
    rw [top_det hij]
    have hs1 := hr.step i hi
    have hs2 := hr.step j hj
    have ht := hr.target
    have hp := hr.pair
    by_cases h1 : g i = j <;> by_cases h2 : g j = i
    · by_cases h3 : i = i₀
      · have : j ≠ i₀ := fun h => hij (h3.trans h.symm)
        simp [h2, h3, this]
        grind
      · by_cases h4 : j = i₀
        · simp [h1, h3, h4]; grind
        · have a1 := (hs1 h3).2.1
          have a2 := (hs2 h4).2.1
          rw [h1] at a1; rw [h2] at a2; omega
    · by_cases h3 : i = i₀
      · exfalso
        have : j = j₀ := by rw [← h1, h3, ht]
        subst this
        exact h2 ((hp hj fun h => hij (h3.trans h.symm)).trans h3.symm)
      · simp [h2, h3]; grind
    · by_cases h3 : j = i₀
      · exfalso
        have : i = j₀ := by rw [← h2, h3, ht]
        subst this
        exact h1 ((hp hi fun h => hij (h.trans h3.symm)).trans h3.symm)
      · simp [h1, h3]; grind
    · simp [h1, h2]; grind

/-- An arrow used inside `U` that is not strictly larger than its reverse is mutual. -/
theorem Rooted.weak {P : Mat N} {U : VSet N} {i₀ j₀ : Fin N} {g : Fin N → Fin N}
    {h : Fin N → Nat} (hr : Rooted P U i₀ j₀ g h) {v : Fin N} (hv : U v = true)
    (hg : U (g v) = true) (hne : g v ≠ v) (hle : P v (g v) ≤ P (g v) v) : g (g v) = v := by
  by_cases h0 : v = i₀
  · subst h0; rw [hr.target] at *; exact hr.pair hg hne
  · rcases (hr.step v hv h0).2.2 with h1 | ⟨h1, h2, _⟩
    · grind
    · rw [h1, hr.target, h2]

theorem Rooted.support {P : Mat N} (hP : ∀ i j, 0 ≤ P i j) {U : VSet N} {i₀ j₀ : Fin N}
    {g : Fin N → Fin N} {h : Fin N → Nat} (hr : Rooted P U i₀ j₀ g h) (h0 : 0 < P i₀ j₀)
    {v : Fin N} (hv : U v = true) : 0 < P v (g v) := by
  by_cases h1 : v = i₀
  · subst h1; rw [hr.target]; exact h0
  · rcases (hr.step v hv h1).2.2 with h2 | ⟨h2, _, h3⟩
    · have := hP (g v) v; grind
    · rw [h2]; exact h3

/-- On `B`, the choice `g` spans every tight subset, and weak arrows are mutual. -/
def SpansIn (P : Mat N) (g : Fin N → Fin N) (B : VSet N) : Prop :=
  (∀ W, Sub W B → Tight P W → edges (det g) W = (card W : Rat) - 1) ∧
  ∀ v, B v = true → B (g v) = true → g v ≠ v → P v (g v) ≤ P (g v) v → g (g v) = v

theorem SpansIn.congr {P : Mat N} {g g' : Fin N → Fin N} {B : VSet N} (h : SpansIn P g B)
    (he : ∀ v, B v = true → g v = g' v) : SpansIn P g' B := by
  refine ⟨fun W hW hT => ?_, fun v hv hg hne hle => ?_⟩
  · rw [← edges_det_congr fun v hv => he v (hW v hv)]; exact h.1 W hW hT
  · have e := he v hv
    rw [← e] at hg hne hle ⊢
    rw [← he _ hg]; exact h.2 v hv hg hne hle

/-- Every port of `U` is reached by a rooted choice that spans all tight subsets. -/
def Good (P : Mat N) (U : VSet N) : Prop :=
  ∀ i j, Port P U i j → ∃ g h, Rooted P U i j g h ∧ SpansIn P g U

/-- Attach a rooted piece `B` to a rooted part `Z` by an arrow into `Z`. -/
theorem Rooted.extend {P : Mat N} {Z B : VSet N} {i₀ j₀ i j : Fin N} {g g' : Fin N → Fin N}
    {h h' : Fin N → Nat} (hz : Rooted P Z i₀ j₀ g h) (hb : Rooted P B i j g' h')
    (hd : ∀ v, B v = true → ¬ Z v = true) (hj : Z j = true)
    (ha : P j i < P i j ∨ (j = i₀ ∧ j₀ = i ∧ 0 < P i i₀))
    (hp : B j₀ = true → j₀ = i ∧ j = i₀) :
    ∃ h'', Rooted P (uni Z B) i₀ j₀ (fun v => if B v then g' v else g v) h'' := by
  obtain ⟨H, hH⟩ := nat_bound h
  have hn0 : ¬ B i₀ = true := fun h0 => hd _ h0 hz.root
  have hZB : ∀ v, Z v = true → ¬ B v = true := fun v h1 h2 => hd v h2 h1
  refine ⟨fun v => if B v then h' v + H + 1 else h v, ⟨by simp [hz.root], by simp [hn0, hz.target],
    fun v hv hne => ?_, fun h1 h2 => ?_⟩⟩
  · by_cases hB : B v = true
    · simp only [hB, ite_true]
      by_cases hvi : v = i
      · subst hvi
        rw [hb.target]
        refine ⟨by simp [hj], ?_, ha.imp id fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
        have := hH j
        simp only [hZB j hj]; grind
      · obtain ⟨h1, h2, h3⟩ := hb.step v hB hvi
        refine ⟨by simp [h1], by simp only [h1, ite_true]; omega, ?_⟩
        rcases h3 with h3 | ⟨h3, h4, h5⟩
        · exact Or.inl h3
        · subst h4; exact absurd hj (hd _ hB)
    · simp only [hB]
      have hZ : Z v = true := by simpa [hB] using hv
      obtain ⟨h1, h2, h3⟩ := hz.step v hZ hne
      exact ⟨by simp [h1], by have h4 := hZB _ h1; simpa [h4] using h2, h3⟩
  · by_cases hB : B j₀ = true
    · obtain ⟨h3, h4⟩ := hp hB
      simp only [hB, ite_true]; rw [h3, hb.target, h4]
    · have hZ : Z j₀ = true := by simpa [hB] using h1
      simp only [hB]; exact hz.pair hZ h2

/-! ## Largest tight subsets -/

theorem exists_max_card {p : VSet N → Prop} (h : ∃ W, p W) :
    ∃ W, p W ∧ ∀ W', p W' → card W' ≤ card W := by
  have hc : ∀ W : VSet N, card W ≤ N := fun W => by
    have := List.length_filter_le W (List.finRange N)
    simpa [card] using this
  obtain ⟨k, ⟨W, hW, hk⟩, hmin⟩ := exists_least (p := fun k => ∃ W, p W ∧ N - card W = k)
    (let ⟨W, hW⟩ := h; ⟨_, W, hW, rfl⟩)
  refine ⟨W, hW, fun W' hW' => ?_⟩
  have h1 := hmin _ ⟨W', hW', rfl⟩
  have h2 := hc W
  have h3 := hc W'
  omega

/-- The largest tight subset of `R` through a given vertex. -/
theorem exists_maxTight {P : Mat N} (h : TN P) {R : VSet N} {v : Fin N} (hv : R v = true) :
    ∃ W, Tight P W ∧ Sub W R ∧ W v = true ∧
      ∀ W', Tight P W' → Sub W' R → W' v = true → Sub W' W := by
  obtain ⟨W, ⟨h1, h2, h3⟩, hm⟩ := exists_max_card
    (p := fun W => Tight P W ∧ Sub W R ∧ W v = true)
    ⟨fun i => decide (i = v), tight_single P v, fun i hi => by simp at hi; rw [hi]; exact hv,
      by simp⟩
  refine ⟨W, h1, h2, h3, fun W' h4 h5 h6 => ?_⟩
  obtain ⟨h7, _, _⟩ := h1.uncross h h4 ⟨v, by simp [h3, h6]⟩
  have h8 := hm (uni W W') ⟨h7, fun i hi => by
    rcases uni_iff.1 hi with h | h
    · exact h2 i h
    · exact h5 i h, by simp [h3]⟩
  have h9 := eq_of_sub_card (A := W) (B := uni W W') (fun i hi => by simp [hi]) h8
  intro i hi
  rw [h9]; simp [hi]

/-- A partition of `U` into good blocks. -/
structure Blocks (P : Mat N) (U : VSet N) (blk : Fin N → VSet N) : Prop where
  self : ∀ v, U v = true → blk v v = true
  sub : ∀ v, U v = true → Sub (blk v) U
  good : ∀ v, U v = true → Good P (blk v)
  same : ∀ v, U v = true → ∀ w, blk v w = true → blk w = blk v

/-- `Z` is a union of blocks. -/
def Saturated (U : VSet N) (blk : Fin N → VSet N) (Z : VSet N) : Prop :=
  ∀ v, U v = true → ¬ Z v = true → ∀ w, blk v w = true → ¬ Z w = true

theorem Blocks.sub_of_sat {P : Mat N} {U Z : VSet N} {blk : Fin N → VSet N} (hb : Blocks P U blk)
    (hs : Saturated U blk Z) {v : Fin N} (hU : U v = true) (hZ : Z v = true) : Sub (blk v) Z := by
  intro w hw
  apply Classical.byContradiction
  intro hn
  have hwU := hb.sub v hU w hw
  have e := hb.same v hU w hw
  exact hs w hwU hn v (by rw [e]; exact hb.self v hU) hZ

theorem Blocks.sat_blk {P : Mat N} {U : VSet N} {blk : Fin N → VSet N} (hb : Blocks P U blk)
    {v : Fin N} (hU : U v = true) : Saturated U blk (blk v) := by
  intro w hw hn x hx hx'
  have e1 := hb.same w hw x hx
  have e2 := hb.same v hU x hx'
  exact hn (by rw [← e2, e1]; exact hb.self w hw)

theorem Saturated.uni {U A B : VSet N} {blk : Fin N → VSet N} (hA : Saturated U blk A)
    (hB : Saturated U blk B) : Saturated U blk (uni A B) := by
  intro v hv hn w hw h
  have hn' : ¬ (A v = true ∨ B v = true) := fun h => hn (uni_iff.2 h)
  rcases uni_iff.1 h with h | h
  · exact hA v hv (fun h => hn' (Or.inl h)) w hw h
  · exact hB v hv (fun h => hn' (Or.inr h)) w hw h

/-- **Mass count.** In a tight set `U`, let `Z` be a proper part containing a port of `U`. Then some
strict arrow leads from the rest of `U` into `Z`. -/
theorem exists_exit {P : Mat N} (h : TN P) {U Z : VSet N} (hU : Tight P U) (hZU : Sub Z U)
    {i₀ j₀ : Fin N} (hi : Z i₀ = true) (hport : Port P U i₀ j₀)
    (hj : U j₀ = true → j₀ ≠ i₀ → Z j₀ = true) (hne : ∃ v, U v = true ∧ ¬ Z v = true) :
    ∃ v j, U v = true ∧ ¬ Z v = true ∧ Z j = true ∧ P j v < P v j := by
  apply Classical.byContradiction
  intro hn
  have hle : ∀ v j, U v = true → ¬ Z v = true → Z j = true → P v j ≤ P j v := by
    intro v j h1 h2 h3
    have : ¬ P j v < P v j := fun h => hn ⟨v, j, h1, h2, h3, h⟩
    grind
  have hP := h.stoch.nonneg
  have hS : Ne' (dif U Z) := let ⟨v, h1, h2⟩ := hne; ⟨v, by simp [h1, h2]⟩
  have hcard : (card U : Rat) = card Z + card (dif U Z) := by
    simp only [card_eq, ← sum_add]
    refine fsum_congr fun i => ?_
    have := hZU i
    by_cases h1 : Z i = true
    · simp [dif, h1, this h1]; grind
    · by_cases h2 : U i = true <;> simp [dif, h1, h2] <;> grind
  have h1 := h.edges_le hS
  have h2 := hU.2
  -- the weight inside `U` splits along `Z`
  have hsplit : edges P U = edges P (dif U Z) +
      ∑ i, ∑ j, if Z i && U j then (if Z j then top P i j else P i j) else 0 := by
    unfold edges
    simp only [← sum_add]
    refine fsum_symm_congr fun i j => ?_
    have a1 := hZU i
    have a2 := hZU j
    by_cases hi1 : Z i = true <;> by_cases hj1 : Z j = true
    · simp [dif, hi1, hj1, a1 hi1, a2 hj1]; grind
    · by_cases hj2 : U j = true
      · have hij : i ≠ j := fun h => hj1 (h ▸ hi1)
        have e1 := top_add (M := P) hij
        have e2 := hle j i hj2 hj1 hi1
        simp [dif, hi1, hj1, hj2, a1 hi1]
        rw [e1]; split <;> grind
      · simp [dif, hi1, hj1, hj2]; grind
    · by_cases hi2 : U i = true
      · have hij : j ≠ i := fun h => hi1 (h ▸ hj1)
        have e1 := top_add (M := P) hij
        have e2 := hle i j hi2 hi1 hj1
        simp [dif, hi1, hj1, hi2, a2 hj1]
        have e3 : top P i j + top P j i = P j i := by rw [Rat.add_comm, e1]; split <;> grind
        rw [e3]; grind
      · simp [dif, hi1, hj1, hi2]; grind
    · simp [dif, hi1, hj1]
      by_cases hi2 : U i = true <;> by_cases hj2 : U j = true <;> simp [hi2, hj2] <;> grind
  -- the part charged to rows of `Z` is strictly below one per row
  have hrow : ∑ i, ∑ j, (if Z i && U j then (if Z j then top P i j else P i j) else 0) <
      ∑ i, if Z i then (1 : Rat) else 0 := by
    have hterm : ∀ i j, (if Z i && U j then (if Z j then top P i j else P i j) else 0) ≤
        if Z i then P i j else 0 := fun i j => by
      have t1 := hP i j
      have t2 := top_le hP i j
      by_cases h1 : Z i = true <;> by_cases h2 : U j = true <;> by_cases h3 : Z j = true <;>
        simp [h1, h2, h3] <;> grind
    have hrow1 : ∀ i, ∑ j, (if Z i then P i j else 0) = if Z i then (1 : Rat) else 0 := by
      intro i
      by_cases h1 : Z i = true
      · simp only [h1, ite_true]; exact h.stoch.row i
      · simp only [h1]; exact sum_zero _
    have strict : ∀ i j, Z i = true → 0 < P i j →
        (U j = true → Z j = true ∧ top P i j = 0) →
        ∑ i, ∑ j, (if Z i && U j then (if Z j then top P i j else P i j) else 0) <
          ∑ i, if Z i then (1 : Rat) else 0 := by
      intro i j h1 h2 h3
      refine fsum_lt (fun i => by rw [← hrow1 i]; exact fsum_le (hterm i)) ⟨i, ?_⟩
      rw [← hrow1 i]
      refine fsum_lt (hterm i) ⟨j, ?_⟩
      by_cases h4 : U j = true
      · obtain ⟨h5, h6⟩ := h3 h4
        simp [h1, h4, h5, h6, h2]
      · simp [h1, h4, h2]
    obtain ⟨_, hp1, hp2⟩ := hport
    by_cases hj0 : j₀ = i₀
    · subst hj0
      exact strict j₀ j₀ hi hp1 fun _ => ⟨hi, top_self P j₀⟩
    · by_cases hU0 : U j₀ = true
      · have hz := hj hU0 hj0
        by_cases hm : maxRel P i₀ j₀ = true
        · exact strict j₀ i₀ hz (hp2 hU0 hj0) fun _ => ⟨hi, by
            simp [top, maxRel_oriented P _ _ hm]⟩
        · exact strict i₀ j₀ hi hp1 fun _ => ⟨hz, by simp [top, hm]⟩
      · exact strict i₀ j₀ hi hp1 fun h => absurd h hU0
  rw [← card_eq] at hrow
  grind

/-- Grow a rooted part block by block until it fills a tight set. -/
theorem grow {P : Mat N} (h : TN P) {U : VSet N} (hU : Tight P U) {blk : Fin N → VSet N}
    (hb : Blocks P U blk) {i₀ j₀ : Fin N} (hport : Port P U i₀ j₀) :
    ∀ (m : Nat) (Z : VSet N) (g : Fin N → Fin N) (ht : Fin N → Nat), card U - card Z ≤ m →
      Rooted P Z i₀ j₀ g ht → Sub Z U → Saturated U blk Z →
      (U j₀ = true → j₀ ≠ i₀ → Z j₀ = true) → (∀ v, Z v = true → SpansIn P g (blk v)) →
      ∃ g' ht', Rooted P U i₀ j₀ g' ht' ∧ ∀ v, U v = true → SpansIn P g' (blk v) := by
  intro m
  induction m with
  | zero =>
    intro Z g ht hm hr hs _ _ hsp
    have : Z = U := eq_of_sub_card hs (by omega)
    subst this; exact ⟨g, ht, hr, hsp⟩
  | succ m ih =>
    intro Z g ht hm hr hs hsat hj hsp
    by_cases hne : ∃ v, U v = true ∧ ¬ Z v = true
    · obtain ⟨v, j, h1, h2, h3, h4⟩ := exists_exit h hU hs hr.root hport hj hne
      have hdis := hsat v h1 h2
      have hpv : Port P (blk v) v j := by
        refine ⟨hb.self v h1, ?_, fun h5 _ => absurd h3 (hdis j h5)⟩
        have := h.stoch.nonneg j v; grind
      obtain ⟨gB, hB, hrB, hsB⟩ := hb.good v h1 v j hpv
      obtain ⟨h'', hr'⟩ := hr.extend hrB hdis h3 (Or.inl h4) fun h5 => by
        have h6 := hb.sub v h1 _ h5
        by_cases h7 : j₀ = i₀
        · exact absurd (h7 ▸ hr.root) (hdis _ h5)
        · exact absurd (hj h6 h7) (hdis _ h5)
      have hsub : Sub (uni Z (blk v)) U := fun w hw => by
        rcases uni_iff.1 hw with h | h
        · exact hs w h
        · exact hb.sub v h1 w h
      refine ih (uni Z (blk v)) _ h'' ?_ hr' hsub (hsat.uni (hb.sat_blk h1))
        (fun a b => by simp [hj a b]) fun w hw => ?_
      · have c1 : card Z < card (uni Z (blk v)) :=
          card_lt (fun i hi => by simp [hi]) ⟨v, by simp [hb.self v h1], by simpa using h2⟩
        have c2 := card_sub hsub
        omega
      · by_cases hwB : blk v w = true
        · rw [hb.same v h1 w hwB]
          exact hsB.congr fun x hx => by simp [hx]
        · have hwZ : Z w = true := by simpa [hwB] using hw
          refine (hsp w hwZ).congr fun x hx => ?_
          have hx' := hb.sub_of_sat hsat (hs w hwZ) hwZ x hx
          have : ¬ blk v x = true := fun h => hdis x h hx'
          simp [this]
    · have : Z = U := funext fun v => by
        have := hs v
        by_cases h1 : Z v = true
        · rw [h1, this h1]
        · by_cases h2 : U v = true
          · exact absurd ⟨v, h2, h1⟩ hne
          · simp_all
      subst this; exact ⟨g, ht, hr, hsp⟩

/-- Start the growth from the block or blocks of the port. -/
theorem grow_start {P : Mat N} (h : TN P) {U : VSet N} (hU : Tight P U) {blk : Fin N → VSet N}
    (hb : Blocks P U blk) {i₀ j₀ : Fin N} (hport : Port P U i₀ j₀) :
    ∃ g ht, Rooted P U i₀ j₀ g ht ∧ ∀ v, U v = true → SpansIn P g (blk v) := by
  obtain ⟨hi, hp1, hp2⟩ := hport
  obtain ⟨g, ht, hr, hsp⟩ := hb.good i₀ hi i₀ j₀
    ⟨hb.self i₀ hi, hp1, fun h1 h2 => hp2 (hb.sub i₀ hi _ h1) h2⟩
  by_cases hc : U j₀ = true ∧ ¬ blk i₀ j₀ = true
  · obtain ⟨hjU, hjB⟩ := hc
    have hij : j₀ ≠ i₀ := fun h => hjB (h ▸ hb.self i₀ hi)
    have hdis := hb.sat_blk hi j₀ hjU hjB
    have hi' : ¬ blk j₀ i₀ = true := fun h => hdis i₀ h (hb.self i₀ hi)
    obtain ⟨g', ht', hr', hsp'⟩ := hb.good j₀ hjU j₀ i₀
      ⟨hb.self j₀ hjU, hp2 hjU hij, fun h1 _ => absurd h1 hi'⟩
    obtain ⟨h'', hr''⟩ := hr.extend hr' hdis (hb.self i₀ hi)
      (Or.inr ⟨rfl, rfl, hp2 hjU hij⟩) fun _ => ⟨rfl, rfl⟩
    refine grow h hU hb ⟨hi, hp1, hp2⟩ _ _ _ h'' (Nat.le_refl _) hr'' (fun w hw => ?_)
      ((hb.sat_blk hi).uni (hb.sat_blk hjU)) (fun _ _ => by simp [hb.self j₀ hjU]) fun w hw => ?_
    · rcases uni_iff.1 hw with h | h
      · exact hb.sub _ hi w h
      · exact hb.sub _ hjU w h
    · by_cases hwB : blk j₀ w = true
      · rw [hb.same j₀ hjU w hwB]
        exact hsp'.congr fun x hx => by simp [hx]
      · have hwZ : blk i₀ w = true := by simpa [hwB] using hw
        rw [hb.same i₀ hi w hwZ]
        refine hsp.congr fun x hx => ?_
        have : ¬ blk j₀ x = true := fun h => hdis x h hx
        simp [this]
  · refine grow h hU hb ⟨hi, hp1, hp2⟩ _ _ _ ht (Nat.le_refl _) hr (hb.sub i₀ hi)
      (hb.sat_blk hi) (fun h1 _ => ?_) fun v hv => ?_
    · apply Classical.byContradiction
      intro h2; exact hc ⟨h1, h2⟩
    · rw [hb.same i₀ hi v hv]; exact hsp

/-- If no weight of `P` crosses, then no arrow chosen from the support of `P` crosses. -/
theorem crossw_det_zero {P : Mat N} (hP : ∀ i j, 0 ≤ P i j) {A B : VSet N}
    (h0 : crossw P A B = 0) {g : Fin N → Fin N}
    (hg : ∀ v, uni A B v = true → 0 < P v (g v)) : crossw (det g) A B = 0 := by
  have hnn : ∀ i j, 0 ≤ (if (dif A B i && dif B A j) || (dif B A i && dif A B j)
      then top P i j else 0) := fun i j => by
    split
    · exact top_nonneg hP i j
    · exact Rat.le_refl
  have hz : ∀ i j, ((dif A B i && dif B A j) || (dif B A i && dif A B j)) = true →
      top P i j = 0 := fun i j hc => by
    have := fsum_eq_zero (hnn i) (fsum_eq_zero (fun i => fsum_nonneg (hnn i)) h0 i) j
    rwa [ite_eq_left hc] at this
  unfold crossw
  refine (fsum_congr fun i => (fsum_congr fun j => ?_).trans (sum_zero _)).trans (sum_zero _)
  split
  · next hc =>
    have hc' : ((dif A B j && dif B A i) || (dif B A j && dif A B i)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at *
      rcases hc with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
    have hij : i ≠ j := by
      intro h; subst h; simp at hc; grind
    have e := top_add (M := P) hij
    rw [hz i j hc, hz j i hc'] at e
    have p1 := hP i j
    have p2 := hP j i
    have z1 : P i j = 0 := by split at e <;> grind
    have hi : uni A B i = true := by simp at hc ⊢; grind
    have : g i ≠ j := fun h => by have := hg i hi; rw [h, z1] at this; grind
    unfold top det; split <;> simp
  · rfl

/-- **Every tight set is good.** -/
theorem tight_good {P : Mat N} (h : TN P) :
    ∀ (m : Nat) (U : VSet N), card U ≤ m → Tight P U → Good P U := by
  intro m
  induction m with
  | zero =>
    intro U hm hU
    have h1 := card_pos hU.1
    have : card U = 0 := by omega
    rw [this] at h1; exact absurd h1 (by decide)
  | succ m ih =>
    intro U hm hU i₀ j₀ hport
    by_cases h1 : ∃ v, U v = true ∧ v ≠ i₀
    case neg =>
      -- a single vertex
      have huniq : ∀ v, U v = true → v = i₀ := fun v hv => by
        apply Classical.byContradiction; intro hn; exact h1 ⟨v, hv, hn⟩
      have hr : Rooted P U i₀ j₀ (fun _ => j₀) (fun _ => 0) :=
        ⟨hport.1, rfl, fun v hv hn => absurd (huniq v hv) hn, fun h2 h3 => absurd (huniq _ h2) h3⟩
      refine ⟨_, _, hr, fun W hW hT => ?_, fun v hv hg hne _ =>
        absurd ((huniq _ hg).trans (huniq v hv).symm) hne⟩
      have : W = U := funext fun v => by
        obtain ⟨w, hw⟩ := hT.1
        have hw0 := huniq w (hW w hw)
        subst hw0
        by_cases hv : v = w
        · rw [hv, hw, hport.1]
        · have a1 : ¬ U v = true := fun h => hv (huniq v h)
          have a2 : ¬ W v = true := fun h => a1 (hW v h)
          simp_all
      subst this; exact hr.spans
    -- a largest proper tight subset
    obtain ⟨u, hu, hui⟩ := h1
    obtain ⟨A, ⟨hAT, hAU, hAp⟩, hmax⟩ := exists_max_card
      (p := fun A => Tight P A ∧ Sub A U ∧ ∃ v, U v = true ∧ A v = false)
      ⟨fun i => decide (i = i₀), tight_single P i₀, fun i hi => by
        simp at hi; rw [hi]; exact hport.1, u, hu, by simpa using hui⟩
    have hAcard : card A < card U := card_lt hAU hAp
    have hex : ∀ v, ∃ B : VSet N, (A v = true → B = A) ∧ (dif U A v = true →
        Tight P B ∧ Sub B (dif U A) ∧ B v = true ∧
          ∀ W', Tight P W' → Sub W' (dif U A) → W' v = true → Sub W' B) := by
      intro v
      by_cases hv : A v = true
      · exact ⟨A, fun _ => rfl, fun h => absurd hv (dif_iff.1 h).2⟩
      · by_cases hv' : dif U A v = true
        · obtain ⟨W, hW⟩ := exists_maxTight h hv'
          exact ⟨W, fun h => absurd h hv, fun _ => hW⟩
        · exact ⟨A, fun h => absurd h hv, fun h => absurd h hv'⟩
    obtain ⟨blk, hblk⟩ := Classical.axiomOfChoice hex
    have hout : ∀ {v}, U v = true → ¬ A v = true → dif U A v = true := fun h1 h2 =>
      dif_iff.2 ⟨h1, h2⟩
    have hb : Blocks P U blk := by
      refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv w hw => ?_⟩
      · by_cases hA : A v = true
        · rw [(hblk v).1 hA]; exact hA
        · exact ((hblk v).2 (hout hv hA)).2.2.1
      · by_cases hA : A v = true
        · rw [(hblk v).1 hA]; exact hAU
        · exact fun w hw => (dif_iff.1 (((hblk v).2 (hout hv hA)).2.1 w hw)).1
      · by_cases hA : A v = true
        · rw [(hblk v).1 hA]; exact ih A (by omega) hAT
        · obtain ⟨b1, b2, _, _⟩ := (hblk v).2 (hout hv hA)
          refine ih _ ?_ b1
          obtain ⟨a, ha⟩ := hAT.1
          have := card_lt (W := blk v) (U := U) (fun w hw => (dif_iff.1 (b2 w hw)).1)
            ⟨a, hAU a ha, by
              have : ¬ blk v a = true := fun h => (dif_iff.1 (b2 a h)).2 ha
              simpa using this⟩
          omega
      · by_cases hA : A v = true
        · rw [(hblk v).1 hA] at hw ⊢; exact (hblk w).1 hw
        · obtain ⟨b1, b2, b3, b4⟩ := (hblk v).2 (hout hv hA)
          obtain ⟨c1, c2, c3, c4⟩ := (hblk w).2 (b2 w hw)
          have s1 : Sub (blk v) (blk w) := c4 _ b1 b2 hw
          have s2 : Sub (blk w) (blk v) := b4 _ c1 c2 (s1 v b3)
          exact eq_of_sub_card s2 (card_sub s1)
    obtain ⟨g, ht, hr, hsp⟩ := grow_start h hU hb hport
    refine ⟨g, ht, hr, fun W hW hT => ?_, fun v hv hg hne hle => hr.weak hv hg hne hle⟩
    by_cases hWA : Ne' (int A W)
    · by_cases hsub : Sub W A
      · obtain ⟨a, ha⟩ := hAT.1
        have := (hsp a (hAU a ha)).1 W
        rw [(hblk a).1 ha] at this
        exact this hsub hT
      · -- `A ∪ W` is all of `U`, so uncrossing applies
        obtain ⟨t1, t2, t3⟩ := hAT.uncross h hT hWA
        have hsU : Sub (uni A W) U := fun v hv => by
          rcases uni_iff.1 hv with h | h
          · exact hAU v h
          · exact hW v h
        have hEq : uni A W = U := by
          apply Classical.byContradiction
          intro hn
          have hp : ∃ v, U v = true ∧ uni A W v = false := by
            apply Classical.byContradiction
            intro hn'
            refine hn (vset_ext fun v => ⟨hsU v, fun h2 => ?_⟩)
            apply Classical.byContradiction
            intro h1
            exact hn' ⟨v, h2, Bool.eq_false_iff.2 h1⟩
          have c1 := hmax _ ⟨t1, hsU, hp⟩
          have c2 := eq_of_sub_card (A := A) (B := uni A W) (fun i hi => by simp [hi]) c1
          exact hsub fun v hv => by rw [c2]; simp [hv]
        obtain ⟨a, ha⟩ := hAT.1
        have hspA := (hsp a (hAU a ha)).1
        rw [(hblk a).1 ha] at hspA
        have s1 := hspA A (fun _ h => h) hAT
        have s2 := hspA (int A W) (fun v hv => (int_iff.1 hv).1) t2
        have s3 := hr.spans
        have s4 := edges_uncross (det g) A W
        have s5 := card_uncross A W
        have s6 := crossw_det_zero h.stoch.nonneg t3 (g := g) fun v hv =>
          hr.support h.stoch.nonneg hport.2.1 (hsU v hv)
        rw [hEq] at s4 s5
        grind
    · obtain ⟨w, hw⟩ := hT.1
      have hwA : ∀ v, W v = true → ¬ A v = true := fun v hv ha => hWA ⟨v, by simp [hv, ha]⟩
      obtain ⟨b1, b2, b3, b4⟩ := (hblk w).2 (hout (hW w hw) (hwA w hw))
      exact (hsp w (hW w hw)).1 W (b4 W hT (fun v hv => hout (hW v hv) (hwA v hv)) hw) hT

end RevPolytope
