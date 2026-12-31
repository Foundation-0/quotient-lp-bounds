import RevPolytope.RowInequality

/-!
# Balanced cycles: how many reversible terms are needed

For `2 ≤ m < k` the least upper bound of the forward weight reached by `m` reversible terms on the
balanced directed cycle of length `k` is `1 - 1 / (m + G)`, where `G` is the supremum of the gains
of the admissible pairs, taken together with zero. This file proves both halves over the rationals
for every `k` and `m`, and then specializes.

* `2 m ≥ k + 2`: the value is exactly `1 - 1 / m`.
* `m ≥ k`: the value is exactly `1 - 1 / k`.
* `m = 2`: the value is `1 - 1 / (2 + (n - 1) t / n)` with `n = k - 1` and
  `n t^(n-1) + (n - 1) t^n = 1`.

Values on cycles of length three, four and five are in `AsymmetricRank2Triangle` and `CycleValues`.
None of the values for `m ≥ 2` is attained.
-/

namespace RevPolytope

/-! ## Choosing columns -/

theorem exists_columns {k : Nat} : ∀ (m : Nat), m ≤ k → ∀ (xs : List (Fin k)), xs.length ≤ m →
    ∃ L : List (Fin k), L.Nodup ∧ L.length = m ∧ ∀ x, x ∈ xs → x ∈ L := by
  intro m hm xs hx
  have h1 : ∀ xs : List (Fin k), ∃ L : List (Fin k), L.Nodup ∧ L.length ≤ xs.length ∧
      ∀ x, x ∈ xs → x ∈ L := by
    intro xs
    induction xs with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons y xs ih =>
      obtain ⟨L, a, b, c⟩ := ih
      by_cases hy : y ∈ L
      · refine ⟨L, a, by simp; omega, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hy
        · exact c x hx
      · refine ⟨y :: L, List.nodup_cons.2 ⟨hy, a⟩, by simp; omega, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · simp [c x hx]
  have h2 : ∀ (j : Nat) (L : List (Fin k)), L.Nodup → L.length + j = m →
      ∃ L' : List (Fin k), L'.Nodup ∧ L'.length = m ∧ ∀ x, x ∈ L → x ∈ L' := by
    intro j
    induction j with
    | zero => intro L a b; exact ⟨L, a, by omega, fun _ h => h⟩
    | succ j ih =>
      intro L a b
      have : ∃ y, y ∉ L := by
        apply Classical.byContradiction
        intro hn
        have hall : ∀ y, y ∈ L := fun y => by
          apply Classical.byContradiction; intro h; exact hn ⟨y, h⟩
        have hp : L.Perm (List.finRange k) :=
          (List.perm_ext_iff_of_nodup a (List.nodup_finRange k)).2 fun y => by simp [hall y]
        have := hp.length_eq
        rw [List.length_finRange] at this; omega
      obtain ⟨y, hy⟩ := this
      obtain ⟨L', a', b', c'⟩ := ih (y :: L) (List.nodup_cons.2 ⟨hy, a⟩) (by simp; omega)
      exact ⟨L', a', b', fun x hx => c' x (by simp [hx])⟩
  obtain ⟨L, a, b, c⟩ := h1 xs
  obtain ⟨L', a', b', c'⟩ := h2 (m - L.length) L a (by omega)
  exact ⟨L', a', b', fun x hx => c' x (c x hx)⟩

/-- The columns outside a list. -/
def others {k : Nat} (L : List (Fin k)) : List (Fin k) :=
  (List.finRange k).filter fun i => decide (i ∉ L)

theorem split_perm {k : Nat} {L : List (Fin k)} (hL : L.Nodup) :
    (L ++ others L).Perm (List.finRange k) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange k)).2 fun i => ?_
  · refine List.nodup_append.2 ⟨hL, (List.nodup_finRange k).filter _, fun a ha b hb hab => ?_⟩
    subst hab
    simp [others] at hb; exact hb ha
  · by_cases hi : i ∈ L <;> simp [others, hi]

theorem others_length {k : Nat} {L : List (Fin k)} (hL : L.Nodup) :
    L.length + (others L).length = k := by
  have := (split_perm hL).length_eq
  simpa using this

theorem mem_others {k : Nat} {L : List (Fin k)} {i : Fin k} : i ∈ others L ↔ i ∉ L := by
  simp [others]

section
variable {k : Nat}

/-- A row is either strictly interior, or its largest entry is one. -/
theorem Row.interior_or {u : Fin k → Rat} (hu : Row u) {c : Fin k} (hc : ∀ i, u i ≤ u c) :
    (∀ i, 0 < u i ∧ u i < 1) ∨ u c = 1 := by
  by_cases h : ∀ i, 0 < u i ∧ u i < 1
  · exact Or.inl h
  · right
    obtain ⟨i, hi⟩ := Classical.not_forall.1 h
    have a1 := hu.lo i
    have a2 := hu.hi i
    have a3 := hu.hi c
    by_cases h0 : u i = 0
    · have b1 := hu.zero i h0
      have b2 := hc (prv i); grind
    · have : u i = 1 := by grind
      have := hc i; grind

/-- Besides a given column, a row has another positive entry. -/
theorem Row.other_pos (hk : 3 ≤ k) {u : Fin k → Rat} (hu : Row u) (c : Fin k) :
    ∃ x, x ≠ c ∧ 0 < u x := by
  have h1 : prv c ≠ c := prv_ne (by omega) c
  by_cases h : 0 < u (prv c)
  · exact ⟨prv c, h1, h⟩
  · have h0 : u (prv c) = 0 := by have := hu.lo (prv c); grind
    refine ⟨prv (prv c), fun h => ?_, by rw [hu.zero _ h0]; decide⟩
    exact nxt_ne_prv hk c ((congrArg nxt h).symm.trans (nxt_prv _))

/-- The weighted column total of a row. -/
def total (L : List (Fin k)) (μ : Rat) (u : Fin k → Rat) : Rat := sum L u + μ * sum (others L) u

/-- **Row lemma.** If `c` bounds all gains, then every balanced row has weighted column total at
least one. The cases of equality are recorded for the strictness proofs. -/
theorem Row.total_ge (hk : 3 ≤ k) {m : Nat} (hm : 2 ≤ m) (hmk : m < k) {c : Rat} (hc0 : 0 ≤ c)
    (hG : ∀ t ηs, Adm k m t ηs → gain t ηs ≤ c) {L : List (Fin k)} (hL : L.Nodup)
    (hlen : L.length = m) {u : Fin k → Rat} (hu : Row u) {x : Fin k} (hx : x ∈ L)
    (hmax : ∀ i, u i ≤ u x) :
    1 ≤ total L (c / (others L).length) u ∧
    (0 < c → total L (c / (others L).length) u ≤ 1 → ∀ o, o ∈ others L → u o = u x) ∧
    (c = 0 → (∀ t ηs, Adm k m t ηs → gain t ηs < 0) → sum L u ≤ 1 →
      ∀ i, i ∈ L → u i = 0 ∨ u i = 1) := by
  have hO : (others L).length = k - m := by have := others_length hL; omega
  have hOne : others L ≠ [] := by intro h; rw [h] at hO; simp at hO; omega
  have hN : (0 : Rat) < (others L).length := by exact_mod_cast List.length_pos_iff.2 hOne
  have hperm := List.perm_cons_erase hx
  have hsL : sum L u = u x + sum (L.erase x) u := sum_perm hperm u
  have hl1 : (L.erase x).length + 1 = m := by
    have := List.length_erase_of_mem hx
    have := List.length_pos_of_mem hx; omega
  have hlo := hu.lo
  have hA0 : 0 ≤ sum (L.erase x) u := sum_nonneg fun i _ => hlo i
  have hO0 : 0 ≤ sum (others L) u := sum_nonneg fun i _ => hlo i
  have hμ : 0 ≤ c / (others L).length := div_nonneg' hc0 (Rat.le_of_lt hN)
  unfold total
  rcases hu.interior_or hmax with hint | h1
  · -- interior rows
    have hbal : u x * prod (L.erase x) u * prod (others L) u = (1 - u x) *
        prod (L.erase x) (fun i => 1 - u i) * prod (others L) (fun i => 1 - u i) := by
      have hb := hu.bal
      rw [← prod_perm (split_perm hL), ← prod_perm (split_perm hL), prod_append, prod_append,
        prod_perm hperm, prod_perm hperm] at hb
      exact hb
    obtain ⟨τ, t0, t1, hS, hcase⟩ := interior_row (k := k) hm hl1 hO hOne (hint x)
      (fun i _ => ⟨(hint i).1, hmax i⟩) (fun i _ => ⟨(hint i).1, hmax i⟩) hbal
    have hx0 := (hint x).1
    have hO' : c / (others L).length * sum (others L) u = c * τ * u x := by rw [hS]; grind
    have hcτ := Rat.mul_nonneg (Rat.mul_nonneg hc0 (Rat.le_of_lt t0)) (Rat.le_of_lt hx0)
    have hApos : 0 < sum (L.erase x) u := by
      cases hl : L.erase x with
      | nil => rw [hl] at hl1; simp at hl1; omega
      | cons y l =>
        have a1 := (hint y).1
        have a2 := sum_nonneg (l := l) (f := u) fun i _ => hlo i
        simp only [sum_cons]; grind
    rw [hsL, hO']
    rcases hcase with hbig | ⟨t, ηs, hA, hd⟩
    · exact ⟨by grind, fun _ h => by grind, fun _ _ h => by grind⟩
    · have g1 := hG t ηs hA
      have e1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hx0) (Rat.le_of_lt t0))
        (b := c - gain t ηs) (by grind)
      have e2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hx0) (b := 1 - τ) (by grind)) hA0
      refine ⟨by grind, fun hcpos hle o ho => ?_, fun h0 hneg hle => ?_⟩
      · have hτ1 : τ = 1 := by
          have e3 : u x * (1 - τ) * sum (L.erase x) u = 0 := by grind
          rcases Rat.mul_eq_zero.1 e3 with h | h
          · rcases Rat.mul_eq_zero.1 h with h | h <;> grind
          · grind
        refine sum_eq_forall (l := others L) (f := u) (g := fun _ => u x) (fun i _ => hmax i) ?_
          o ho
        rw [sum_const, hS, hτ1]; grind
      · exfalso
        have g2 := hneg t ηs hA
        have e3 := Rat.mul_pos (Rat.mul_pos hx0 t0) (b := - gain t ηs) (by grind)
        grind
  · -- rows with an entry equal to one
    refine ⟨?_, fun hcpos hle => ?_, fun _ _ hle i hi => ?_⟩
    · have := Rat.mul_nonneg hμ hO0; grind
    · exfalso
      obtain ⟨y, hy, hypos⟩ := hu.other_pos hk x
      by_cases hyL : y ∈ L
      · have a1 : y ∈ L.erase x := (List.mem_erase_of_ne hy).2 hyL
        have a2 := le_sum (l := L.erase x) (f := u) (fun i _ => hlo i) a1
        have := Rat.mul_nonneg hμ hO0; grind
      · have a2 := le_sum (l := others L) (f := u) (fun i _ => hlo i) (mem_others.2 hyL)
        have := Rat.mul_pos (div_pos' hcpos hN) (b := sum (others L) u) (by grind)
        grind
    · by_cases hix : i = x
      · exact Or.inr (hix ▸ h1)
      · have a1 : i ∈ L.erase x := (List.mem_erase_of_ne hix).2 hi
        have a2 := le_sum (l := L.erase x) (f := u) (fun i _ => hlo i) a1
        have := hlo i
        exact Or.inl (by grind)

/-- Columns chosen for all rows at once, with the weighted average of the column totals. -/
theorem select_columns {m : Nat} (hm : 2 ≤ m) (hmk : m < k) {w : Fin m → Rat}
    {u : Fin m → Fin k → Rat} {d : Rat} (hcol : ∀ i, ∑ h, w h * u h i = d) (c : Rat) :
    ∃ (L : List (Fin k)) (x : Fin m → Fin k), L.Nodup ∧ L.length = m ∧ (∀ h, x h ∈ L) ∧
      (∀ h i, u h i ≤ u h (x h)) ∧
      ∑ h, w h * total L (c / (others L).length) (u h) = ((m : Rat) + c) * d := by
  have hmax : ∀ h, ∃ x, ∀ i, u h i ≤ u h x := fun h => by
    obtain ⟨x, _, hx⟩ := exists_min (List.finRange k)
      (List.ne_nil_of_mem (mem_fin ⟨0, by omega⟩)) fun i => - u h i
    exact ⟨x, fun i => by have := hx i (mem_fin i); grind⟩
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice hmax
  obtain ⟨L, a, b, hin⟩ := exists_columns m (by omega) ((List.finRange m).map x) (by simp)
  refine ⟨L, x, a, b, fun h => hin _ (List.mem_map.2 ⟨h, mem_fin h, rfl⟩), hx, ?_⟩
  have hO : (others L).length = k - m := by have := others_length a; omega
  have hN : (0 : Rat) < (others L).length := by
    rw [hO]; exact_mod_cast (show 0 < k - m by omega)
  have key : ∀ l : List (Fin k), ∑ h, w h * sum l (u h) = (l.length : Rat) * d := fun l => by
    rw [← sum_const, ← sum_congr (fun i _ => hcol i), sum_comm]
    exact fsum_congr fun h => (sum_mul_left _ _ _).symm
  have e : ∀ h, w h * total L (c / (others L).length) (u h) =
      w h * sum L (u h) + c / (others L).length * (w h * sum (others L) (u h)) := fun h => by
    unfold total; grind
  rw [fsum_congr e, sum_add, sum_mul_left, key, key, b]
  grind

/-- Positive weights force the strict inequality once one row is strict. -/
theorem weighted_gt {m : Nat} {w T : Fin m → Rat} (hw : ∀ h, 0 ≤ w h) (h1 : ∑ h, w h = 1)
    (hT : ∀ h, 0 < w h → 1 ≤ T h) :
    1 < ∑ h, w h * T h ∨ ∀ h, 0 < w h → T h ≤ 1 := by
  have hle : ∀ h, w h ≤ w h * T h := fun h => by
    by_cases hp : 0 < w h
    · have := Rat.mul_nonneg (hw h) (b := T h - 1) (by have := hT h hp; grind); grind
    · have : w h = 0 := by have := hw h; grind
      rw [this]; grind
  by_cases hs : ∃ h, 0 < w h ∧ 1 < T h
  · obtain ⟨h, a, b⟩ := hs
    left
    rw [← h1]
    refine fsum_lt hle ⟨h, ?_⟩
    have := Rat.mul_pos a (b := T h - 1) (by grind); grind
  · right
    intro h hp
    apply Classical.byContradiction
    intro hn; exact hs ⟨h, hp, by grind⟩

theorem lt_of_excess {a e : Rat} (he : 0 < e) (h : 1 < e * (1 - a)) : a < 1 - 1 / e := by
  have h1 : 1 / e < 1 - a := by rw [div_lt_iff' he]; grind
  grind

/-- A row with all entries equal has entries one half. -/
theorem Row.const (hk : 3 ≤ k) {u : Fin k → Rat} (hu : Row u) {v : Rat} (hv : ∀ i, u i = v) :
    v = 1 / 2 := by
  have hb := hu.bal
  have e1 : ∏ i, u i = v ^ k := (prod_congr fun i _ => hv i).trans (fprod_const v)
  have e2 : ∏ i, (1 - u i) = (1 - v) ^ k :=
    (prod_congr fun i _ => by rw [hv i]).trans (fprod_const (1 - v))
  rw [e1, e2] at hb
  have i0 : Fin k := ⟨0, by omega⟩
  have a1 := hu.lo i0
  have a2 := hu.hi i0
  rw [hv] at a1 a2
  rcases Std.lt_trichotomy (a := v) (b := 1 - v) with h | h | h
  · have := pow_lt_pow' a1 h (show 0 < k by omega); grind
  · grind
  · have := pow_lt_pow' (by grind) h (show 0 < k by omega); grind

/-- **Upper law, positive excess.** If a positive `c` bounds the gain of every admissible pair, then
`m` reversible terms stay strictly below `1 - 1 / (m + c)` on the balanced cycle. -/
theorem upper_law (hk : 3 ≤ k) {m : Nat} (hm : 2 ≤ m) (hmk : m < k) {c : Rat} (hc : 0 < c)
    (hG : ∀ t ηs, Adm k m t ηs → gain t ηs ≤ c) {a : Rat} (h : Realizable k m a) :
    a < 1 - 1 / ((m : Rat) + c) := by
  have hm' : (2 : Rat) ≤ m := by exact_mod_cast hm
  obtain ⟨w, u, hw, h1, hrow, hcol⟩ := h.rows hk
  obtain ⟨L, x, a1, a2, a3, a4, hsum⟩ := select_columns hm hmk hcol c
  have hO : (others L).length = k - m := by have := others_length a1; omega
  have hT := fun h (hp : 0 < w h) =>
    (hrow h hp).total_ge hk hm hmk (Rat.le_of_lt hc) hG a1 a2 (a3 h) (a4 h)
  refine lt_of_excess (by grind) ?_
  rw [← hsum]
  rcases weighted_gt hw h1 fun h hp => (hT h hp).1 with hgt | heq
  · exact hgt
  · -- equality everywhere would make every row constant
    exfalso
    obtain ⟨o, ho⟩ : ∃ o, o ∈ others L := by
      cases hl : others L with
      | nil => rw [hl] at hO; simp at hO; omega
      | cons y l => exact ⟨y, by simp⟩
    have hmaxo : ∀ h, 0 < w h → ∀ i, u h i ≤ u h o := fun h hp i => by
      rw [(hT h hp).2.1 hc (heq h hp) o ho]; exact a4 h i
    have hconst : ∀ h, 0 < w h → ∀ i, u h i = u h o := by
      intro h hp i
      have hz : ∑ h, w h * (u h o - u h i) = 0 := by
        have e : ∀ h, w h * (u h o - u h i) = w h * u h o - w h * u h i := fun h => by grind
        rw [fsum_congr e, sum_sub, hcol, hcol]; grind
      have := fsum_eq_zero (fun h => by
        by_cases hp : 0 < w h
        · exact Rat.mul_nonneg (hw h) (by have := hmaxo h hp i; grind)
        · have : w h = 0 := by have := hw h; grind
          rw [this]; grind) hz h
      rcases Rat.mul_eq_zero.1 this with h | h <;> grind
    have hhalf : ∀ h, 0 < w h → u h o = 1 / 2 := fun h hp => (hrow h hp).const hk (hconst h hp)
    have hd : 1 - a = 1 / 2 := by
      rw [← hcol o]
      have e : ∑ h, w h * u h o = ∑ h, w h * (1 / 2) := fsum_congr fun h => by
        by_cases hp : 0 < w h
        · rw [hhalf h hp]
        · have : w h = 0 := by have := hw h; grind
          rw [this]; grind
      rw [e, sum_mul_right, h1]; grind
    have hle : ∑ h, w h * total L (c / (others L).length) (u h) ≤ 1 := by
      rw [← h1]
      refine fsum_le fun h => ?_
      by_cases hp : 0 < w h
      · have := Rat.mul_nonneg (hw h) (b := 1 - total L (c / (others L).length) (u h))
          (by have := heq h hp; grind)
        grind
      · have : w h = 0 := by have := hw h; grind
        rw [this]; grind
    rw [hsum, hd] at hle
    grind

/-- With `2 m ≥ k + 2` every admissible pair has negative gain. -/
theorem gain_neg {m : Nat} (hmk : m ≤ k) (h2 : k + 2 ≤ 2 * m) {t : Rat}
    {ηs : List Rat} (h : Adm k m t ηs) (hm3 : 3 ≤ m) : gain t ηs < 0 := by
  have ht := h.pos
  have hbig : ∃ η, η ∈ ηs ∧ t ≤ η := by
    apply Classical.byContradiction
    intro hn
    have hlt : ∀ η, η ∈ ηs → η < t := fun η hη => by
      apply Classical.byContradiction; intro h'; exact hn ⟨η, hη, by grind⟩
    cases hl : ηs with
    | nil => have := h.len; rw [hl] at this; simp at this; omega
    | cons η l =>
      have b1 := h.odds η (by simp [hl])
      have b2 := hlt η (by simp [hl])
      have b3 : prod l (fun η => η) ≤ t ^ l.length := by
        rw [← prod_const]
        exact prod_le (fun y hy => Rat.le_of_lt (h.odds y (by simp [hl, hy])).1)
          fun y hy => Rat.le_of_lt (hlt y (by simp [hl, hy]))
      have b4 := h.prod_eq
      have b5 := h.len
      rw [hl] at b4 b5
      simp only [prod_cons, List.length_cons] at b4 b5
      have b6 := pow_anti (Rat.le_of_lt ht) h.le_one (show k - m + 1 ≤ l.length + 1 by omega)
      have b7 := pow_pos' ht l.length
      have b8 := Rat.mul_nonneg (Rat.le_of_lt b1.1) (b := t ^ l.length - prod l fun η => η)
        (by grind)
      have b9 := Rat.mul_pos (a := t - η) (by grind) b7
      rw [← b4, Rat.pow_succ] at b6
      grind
  obtain ⟨η, hη, hle⟩ := hbig
  have hterm : ∀ y, y ∈ ηs → 0 < y / (1 + y) := fun y hy => by
    have := (h.odds y hy).1; exact div_pos' this (by grind)
  have hsum : η / (1 + η) < sum ηs fun y => y / (1 + y) := by
    have p := List.perm_cons_erase hη
    rw [sum_perm p]
    have hlen : (ηs.erase η).length + 1 = ηs.length := by
      have := List.length_erase_of_mem hη
      have := List.length_pos_of_mem hη; omega
    cases hl : ηs.erase η with
    | nil => rw [hl] at hlen; have := h.len; simp at hlen; omega
    | cons z l =>
      have hz : ∀ y, y ∈ z :: l → 0 < y / (1 + y) := fun y hy =>
        hterm y (List.mem_of_mem_erase (hl ▸ hy))
      have c1 := hz z (by simp)
      have c2 := sum_nonneg (l := l) (f := fun y => y / (1 + y)) fun y hy =>
        Rat.le_of_lt (hz y (by simp [hy]))
      simp only [sum_cons]; grind
  have h3 : t / (1 + t) ≤ η / (1 + η) := by
    have := (h.odds η hη).1
    rw [div_le_iff' (by grind)]
    have e : η / (1 + η) * (1 + t) = η * (1 + t) / (1 + η) := by grind
    rw [e, le_div_iff' (by grind)]; grind
  have h4 := Rat.mul_pos (a := 1 + t) (by grind)
    (b := (sum ηs fun y => y / (1 + y)) - t / (1 + t)) (by grind)
  have h5 : (1 + t) * (t / (1 + t)) = t := by grind
  unfold gain
  grind

/-- **Upper law, zero excess.** If `m < k` and `2 m ≥ k + 2`, then `m` reversible terms stay
strictly below `1 - 1 / m`. -/
theorem upper_law_zero (hk : 3 ≤ k) {m : Nat} (hmk : m < k) (h2 : k + 2 ≤ 2 * m) {a : Rat}
    (h : Realizable k m a) : a < 1 - 1 / (m : Rat) := by
  have hm3 : 3 ≤ m := by omega
  have hm3' : (3 : Rat) ≤ m := by exact_mod_cast hm3
  have hneg : ∀ t ηs, Adm k m t ηs → gain t ηs < 0 := fun t ηs hA =>
    gain_neg (by omega) h2 hA hm3
  obtain ⟨w, u, hw, h1, hrow, hcol⟩ := h.rows hk
  obtain ⟨L, x, a1, a2, a3, a4, hsum⟩ := select_columns (by omega) hmk hcol 0
  have hT := fun h (hp : 0 < w h) => (hrow h hp).total_ge hk (by omega) hmk Rat.le_refl
    (fun t ηs hA => Rat.le_of_lt (hneg t ηs hA)) a1 a2 (a3 h) (a4 h)
  have htot : ∀ h, total L (0 / (others L).length) (u h) = sum L (u h) := fun h => by
    unfold total; grind
  refine lt_of_excess (by grind) ?_
  have hsum' : (m : Rat) * (1 - a) = ((m : Rat) + 0) * (1 - a) := by grind
  rw [hsum', ← hsum]
  rcases weighted_gt hw h1 fun h hp => (hT h hp).1 with hgt | heq
  · exact hgt
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i, i ∈ L := by
      cases hl : L with
      | nil => rw [hl] at a2; simp at a2; omega
      | cons y l => exact ⟨y, by simp⟩
    -- the column before `i` is full wherever column `i` is empty
    have hprev : ∀ h, 0 < w h → 1 - u h i ≤ u h (prv i) := fun h hp => by
      have hr := hrow h hp
      have := (hT h hp).2.2 rfl hneg (by have := heq h hp; rwa [htot] at this) i hi
      have h3 := hr.lo (prv i)
      rcases this with h0 | h0
      · rw [hr.zero i h0, h0]; grind
      · grind
    have hd : 1 - (1 - a) ≤ 1 - a := by
      rw [← hcol i, ← h1, ← sum_sub, hcol i, ← hcol (prv i)]
      refine fsum_le fun h => ?_
      by_cases hp : 0 < w h
      · have := Rat.mul_nonneg (hw h) (b := u h (prv i) - (1 - u h i))
          (by have := hprev h hp; grind)
        grind
      · have : w h = 0 := by have := hw h; grind
        rw [this]; grind
    have hle : ∑ h, w h * total L (0 / (others L).length) (u h) ≤ 1 := by
      rw [← h1]
      refine fsum_le fun h => ?_
      by_cases hp : 0 < w h
      · have := Rat.mul_nonneg (hw h) (b := 1 - total L (0 / (others L).length) (u h))
          (by have := heq h hp; grind)
        grind
      · have : w h = 0 := by have := hw h; grind
        rw [this]; grind
    rw [hsum] at hle
    have := Rat.mul_nonneg (a := (m : Rat) - 3) (b := 1 - a) (by grind) (by grind)
    grind

end

/-! ## The matching construction -/

theorem fsum_get : ∀ (l : List Rat) (f : Rat → Rat), ∑ i : Fin l.length, f l[i] = sum l f
  | [], _ => rfl
  | a :: l, f => by
    have := fsum_get l f
    simp only [List.length_cons, sum_cons, ← this]
    rw [fsum_succ]; rfl

/-- Products over the first `r` of `k` columns, with a constant on the others. -/
theorem fprod_prefix (c : Rat) : ∀ (l : List Rat) (n : Nat),
    ∏ i : Fin (l.length + n), (if h : i.val < l.length then l[i.val] else c) =
      prod l (fun y => y) * c ^ n
  | [], n => by
    have : ∏ i : Fin (([] : List Rat).length + n), (if h : i.val < ([] : List Rat).length then
        ([] : List Rat)[i.val] else c) = ∏ _i : Fin (([] : List Rat).length + n), c :=
      prod_congr fun i _ => by simp
    rw [this, fprod_const]; simp
  | a :: l, n => by
    have ih := fprod_prefix c l n
    have hn : (a :: l).length + n = (l.length + n) + 1 := by simp; omega
    have cast : ∀ (M : Nat) (e : (a :: l).length + n = M),
        ∏ i : Fin ((a :: l).length + n), (if h : i.val < (a :: l).length then (a :: l)[i.val]
          else c) =
        ∏ i : Fin M, (if h : i.val < (a :: l).length then (a :: l)[i.val] else c) := by
      intro M e; subst e; rfl
    rw [cast _ hn, fprod_succ, prod_cons]
    have e2 : ∏ i : Fin (l.length + n), (if h : i.succ.val < (a :: l).length then
        (a :: l)[i.succ.val] else c) = prod l (fun y => y) * c ^ n := by
      rw [← ih]
      refine prod_congr fun i _ => ?_
      by_cases h : i.val < l.length <;> simp [h]
    rw [e2]; simp; grind

section
variable {k : Nat}

theorem cancel_inv {x K : Rat} (hK : 0 < K) : x = x * K * (1 / K) := by grind

theorem final_estimate {ε C r Q W b : Rat} (h2 : 0 ≤ (1 - b) * (W - Q))
    (h3 : 0 ≤ ε * (2 * r - C)) (h4 : ε * (2 * r) < Q * (1 - b) - 1) :
    1 + ε * C < (1 - b) * W := by grind

theorem lt_one_sub {x b : Rat} (h : x < 1 - b) : b < 1 - x := by grind

/-- **Lower law.** Every admissible pair is approached: for `m ≤ k` and `b < 1 - 1 / (m + gain)`
some mixture of `m` reversible matrices equals a balanced cycle with forward weight above `b`. -/
theorem lower_law (hk : 3 ≤ k) {m : Nat} (hm : 2 ≤ m) (hmk : m ≤ k) {t : Rat} {ηs : List Rat}
    (hA : Adm k m t ηs) {b : Rat} (hb : b < 1 - 1 / ((m : Rat) + gain t ηs)) :
    ∃ a, Realizable k m a ∧ b < a := by
  obtain ⟨hlen, ht0, ht1, hη, hprod⟩ := hA
  obtain ⟨n, hkn⟩ : ∃ n, k = ηs.length + n := ⟨k - ηs.length, by omega⟩
  have hexp : k - m + 1 = n := by omega
  rw [hexp] at hprod
  -- limiting failures of the last row, in units where the free columns have failure one
  let β : Fin ηs.length → Rat := fun j => (1 + t) * (ηs[j] / (1 + ηs[j]))
  have hη' : ∀ j : Fin ηs.length, 0 < ηs[j] ∧ ηs[j] ≤ 1 := fun j =>
    hη _ (List.getElem_mem j.isLt)
  have hβ0 : ∀ j, 0 < β j := fun j => by
    have := (hη' j).1
    exact Rat.mul_pos (by grind) (div_pos' this (by grind))
  have hβ1 : ∀ j, β j ≤ 1 := fun j => by
    obtain ⟨h1, h2⟩ := hη' j
    have e : β j = (1 + t) * ηs[j] / (1 + ηs[j]) := by
      show (1 + t) * (ηs[j] / (1 + ηs[j])) = _; grind
    rw [e, div_le_iff' (by grind)]
    have := Rat.mul_nonneg (Rat.le_of_lt h1) (b := 1 - t) (by grind); grind
  have hβsum : ∑ j, β j = (1 + t) * sum ηs fun η => η / (1 + η) := by
    rw [← fsum_get, ← sum_mul_left]
  have hr0 : (0 : Rat) ≤ ηs.length := by exact_mod_cast Nat.zero_le _
  have hmr : (m : Rat) = (ηs.length : Rat) + 1 := by rw [← hlen]; push_cast; rfl
  -- the limiting value of `1 / (1 - a)`
  let Q : Rat := 1 + t + ∑ j, (1 - β j)
  have hQe : Q = (m : Rat) + gain t ηs := by
    show 1 + t + ∑ j, (1 - β j) = _
    rw [sum_sub, fsum_const, hβsum, hmr]; unfold gain; grind
  have hQ1 : 1 < Q := by
    have : 0 ≤ ∑ j, (1 - β j) := fsum_nonneg fun j => by have := hβ1 j; grind
    show 1 < 1 + t + ∑ j, (1 - β j); grind
  rw [← hQe] at hb
  have hδ : 0 < Q * (1 - b) - 1 := by
    have h1 : 1 / Q < 1 - b := by grind
    rw [div_lt_iff' (by grind)] at h1; grind
  -- the size of the exceptional odds
  obtain ⟨K, hKe⟩ : ∃ K : Rat, K = 3 + 2 * ηs.length / (Q * (1 - b) - 1) := ⟨_, rfl⟩
  have hKx : 0 ≤ 2 * (ηs.length : Rat) / (Q * (1 - b) - 1) :=
    div_nonneg' (by grind) (Rat.le_of_lt hδ)
  have hK3 : 3 ≤ K := by rw [hKe]; grind
  have hKδ : 2 * (ηs.length : Rat) < (1 + K) * (Q * (1 - b) - 1) := by
    have : (1 + K) * (Q * (1 - b) - 1) = 4 * (Q * (1 - b) - 1) + 2 * ηs.length := by
      rw [hKe]; grind
    grind
  have hK0 : 0 < K := by grind
  have hKpow : K ≤ K ^ (k - 1) := by
    have := pow_mono (K := K) (by grind) (show 1 ≤ k - 1 by omega)
    have e : K ^ 1 = K := by grind
    rwa [e] at this
  have hP0 : 0 < K ^ (k - 1) := pow_pos' hK0 _
  let μ : Rat := K ^ (k - 1) / (1 + K ^ (k - 1))
  let ε : Rat := (1 / K) / (1 + 1 / K)
  have hε : ε = 1 / (1 + K) := by show (1 / K) / (1 + 1 / K) = _; grind
  have hε0 : 0 < ε := by rw [hε]; exact div_pos' (by decide) (by grind)
  have hε4 : ε ≤ 1 / 4 := by rw [hε, div_le_iff' (by grind)]; grind
  have hμ1 : μ < 1 := by
    show K ^ (k - 1) / (1 + K ^ (k - 1)) < 1; rw [div_lt_iff' (by grind)]; grind
  have hμ3 : 3 / 4 ≤ μ := by
    show 3 / 4 ≤ K ^ (k - 1) / (1 + K ^ (k - 1)); rw [le_div_iff' (by grind)]; grind
  -- weights
  let c : Fin ηs.length → Rat := fun j => (1 - β j) / (μ - ε)
  have hgap : 0 < μ - ε := by grind
  have hc0 : ∀ j, 0 ≤ c j := fun j => div_nonneg' (by have := hβ1 j; grind) (Rat.le_of_lt hgap)
  have hcβ : ∀ j, c j * (μ - ε) = 1 - β j := fun j => by
    show (1 - β j) / (μ - ε) * (μ - ε) = _; grind
  have hc1 : ∀ j, 1 - β j ≤ c j := fun j => by
    have h1 := hcβ j
    have := Rat.mul_nonneg (hc0 j) (b := 1 - (μ - ε)) (by grind); grind
  have hc2 : ∀ j, c j ≤ 2 := fun j => by
    show (1 - β j) / (μ - ε) ≤ 2
    rw [div_le_iff' hgap]; have := hβ0 j; grind
  let C : Rat := ∑ j, c j
  have hC0 : 0 ≤ C := fsum_nonneg hc0
  have hC2 : C ≤ 2 * ηs.length := by
    have := fsum_le hc2; rw [fsum_const] at this
    show ∑ j, c j ≤ _; grind
  let W : Rat := 1 + t + C
  have hW : Q ≤ W := by
    have := fsum_le hc1
    show 1 + t + ∑ j, (1 - β j) ≤ 1 + t + ∑ j, c j; grind
  have hW0 : 0 < W := by grind
  subst hlen
  let w : Fin (ηs.length + 1) → Rat := fun h =>
    if hh : h.val < ηs.length then c ⟨h, hh⟩ / W else (1 + t) / W
  let z : Fin (ηs.length + 1) → Fin k → Rat := fun h i =>
    if h.val < ηs.length then (if i.val = h.val then K ^ (k - 1) else 1 / K)
    else (if hi : i.val < ηs.length then ηs[i.val] else 1 / t)
  refine ⟨1 - (1 + ε * C) / W, realizable_of_odds hk (w := w) (z := z) ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro h
    show 0 ≤ (if hh : h.val < ηs.length then c ⟨h, hh⟩ / W else (1 + t) / W)
    split
    · exact div_nonneg' (hc0 _) (Rat.le_of_lt hW0)
    · exact div_nonneg' (by grind) (Rat.le_of_lt hW0)
  · rw [fsum_succ_last]
    simp only [w, Fin.val_castSucc, Fin.is_lt, Fin.val_last, Nat.lt_irrefl, dite_true, dite_false]
    rw [sum_div]
    show C / W + (1 + t) / W = 1
    have : C + (1 + t) = W := by show C + (1 + t) = 1 + t + C; grind
    have e : C / W + (1 + t) / W = (C + (1 + t)) / W := by grind
    rw [e, this]; exact Rat.mul_inv_cancel _ (by grind)
  · intro h i
    show 0 < (if h.val < ηs.length then (if i.val = h.val then K ^ (k - 1) else 1 / K)
      else (if hi : i.val < ηs.length then ηs[i.val] else 1 / t))
    split
    · split
      · exact hP0
      · exact div_pos' (by decide) hK0
    · split
      · next hi => exact (hη' ⟨i, hi⟩).1
      · exact div_pos' (by decide) ht0
  · intro h
    by_cases hh : h.val < ηs.length
    · -- one large odd against `k - 1` small ones
      have e : ∏ i, z h i = ∏ i : Fin k,
          ((if i = ⟨h.val, by omega⟩ then K ^ (k - 1) * K else 1) * (1 / K)) := by
        refine prod_congr fun i _ => ?_
        simp only [z, hh, ite_true]
        by_cases hi : i.val = h.val
        · have : i = ⟨h.val, by omega⟩ := Fin.ext hi
          simp only [this, ite_true]; exact cancel_inv hK0
        · have : i ≠ ⟨h.val, by omega⟩ := fun e => hi (congrArg Fin.val e)
          simp only [hi, this, ite_false]; grind
      rw [e, prod_mul, fprod_single _ fun _ => K ^ (k - 1) * K, fprod_const, ← Rat.pow_succ,
        show k - 1 + 1 = k by omega, ← mul_pow']
      have : K * (1 / K) = 1 := by grind
      rw [this, one_pow']
    · have e : ∏ i, z h i = ∏ i : Fin k, if hi : i.val < ηs.length then ηs[i.val] else 1 / t :=
        prod_congr fun i _ => by simp only [z, hh, ite_false]
      have cast : ∀ (M : Nat) (_ : k = M), (∏ i : Fin k, if hi : i.val < ηs.length then ηs[i.val]
          else 1 / t) = ∏ i : Fin M, if hi : i.val < ηs.length then ηs[i.val] else 1 / t := by
        intro M e; subst e; rfl
      rw [e, cast _ hkn, fprod_prefix, hprod, ← mul_pow']
      have : t * (1 / t) = 1 := by grind
      rw [this, one_pow']
  · intro i
    rw [fsum_succ_last]
    simp only [w, z, Fin.val_castSucc, Fin.is_lt, Fin.val_last, Nat.lt_irrefl, dite_true,
      dite_false, ite_true, ite_false]
    by_cases hi : i.val < ηs.length
    · simp only [hi, dite_true]
      have e : ∀ j : Fin ηs.length, c j / W * ((if i.val = j.val then K ^ (k - 1) else 1 / K) /
          (1 + if i.val = j.val then K ^ (k - 1) else 1 / K)) =
          ε / W * c j + if j = ⟨i.val, hi⟩ then c j * (μ - ε) / W else 0 := by
        intro j
        by_cases hj : j = ⟨i.val, hi⟩
        · have : i.val = j.val := by rw [hj]
          simp only [hj, ite_true]
          show c ⟨i.val, hi⟩ / W * μ = ε / W * c ⟨i.val, hi⟩ + c ⟨i.val, hi⟩ * (μ - ε) / W
          grind
        · have : i.val ≠ j.val := fun e => hj (Fin.ext e.symm)
          simp only [hj, this, ite_false]
          show c j / W * ε = ε / W * c j + 0
          grind
      have hq : (1 + t) / W * (ηs[i.val] / (1 + ηs[i.val])) = β ⟨i.val, hi⟩ / W := by
        show _ = (1 + t) * (ηs[i.val] / (1 + ηs[i.val])) / W; grind
      rw [hq, fsum_congr e, sum_add, sum_mul_left,
        fsum_single ⟨i.val, hi⟩ fun j => c j * (μ - ε) / W, hcβ]
      show ε / W * C + (1 - β ⟨i.val, hi⟩) / W + β ⟨i.val, hi⟩ / W = _
      grind
    · simp only [hi, dite_false]
      have e : ∀ j : Fin ηs.length, c j / W * ((if i.val = j.val then K ^ (k - 1) else 1 / K) /
          (1 + if i.val = j.val then K ^ (k - 1) else 1 / K)) = ε / W * c j := by
        intro j
        have : i.val ≠ j.val := fun e => hi (by rw [e]; exact j.isLt)
        simp only [this, ite_false]
        show c j / W * ε = ε / W * c j
        grind
      have hq : (1 + t) / W * (1 / t / (1 + 1 / t)) = 1 / W := by grind
      rw [hq, fsum_congr e, sum_mul_left]
      show ε / W * C + 1 / W = _
      grind
  · have h1 : (1 + ε * C) / W < 1 - b := by
      rw [div_lt_iff' hW0]
      have hb1 : 0 < 1 - b := by
        have : 0 < Q * (1 - b) := by grind
        apply Classical.byContradiction
        intro hn
        have := Rat.mul_nonneg (a := Q) (b := b - 1) (by grind) (by grind); grind
      have h2 := Rat.mul_nonneg (Rat.le_of_lt hb1) (b := W - Q) (by grind)
      have h3 := Rat.mul_nonneg (Rat.le_of_lt hε0) (b := 2 * ηs.length - C) (by grind)
      have h4 : ε * (2 * (ηs.length : Rat)) < Q * (1 - b) - 1 := by
        have e : ε * (2 * (ηs.length : Rat)) = 2 * (ηs.length : Rat) / (1 + K) := by
          rw [hε]; grind
        rw [e, div_lt_iff' (by grind)]; grind
      exact final_estimate h2 h3 h4
    exact lt_one_sub h1

/-! ## Exact values -/

/-- Admissible pairs with gain arbitrarily close to zero. -/
theorem small_gain (k : Nat) {m : Nat} (hm : 2 ≤ m) {δ : Rat} (hδ : 0 < δ) :
    ∃ t ηs, Adm k m t ηs ∧ -δ < gain t ηs := by
  have hr0 : (0 : Rat) ≤ (m - 1 : Nat) := by exact_mod_cast Nat.zero_le _
  let s : Rat := δ / (δ + 2 * (m - 1 : Nat))
  have hD : 0 < δ + 2 * ((m - 1 : Nat) : Rat) := by grind
  have hs0 : 0 < s := div_pos' hδ hD
  have hs1 : s ≤ 1 := by show δ / _ ≤ 1; rw [div_le_iff' hD]; grind
  have hsδ : 2 * ((m - 1 : Nat) : Rat) * s < δ := by
    have e : s * (δ + 2 * ((m - 1 : Nat) : Rat)) = δ := by
      show δ / (δ + 2 * ((m - 1 : Nat) : Rat)) * _ = δ; grind
    have := Rat.mul_pos hs0 hδ; grind
  have hn : 1 ≤ k - m + 1 := by omega
  have hη0 : 0 < s ^ (k - m + 1) := pow_pos' hs0 _
  have hηs : s ^ (k - m + 1) ≤ s := by
    have := pow_anti (Rat.le_of_lt hs0) hs1 hn
    have e : s ^ 1 = s := by grind
    rwa [e] at this
  have ht0 : 0 < s ^ (m - 1) := pow_pos' hs0 _
  have ht1 : s ^ (m - 1) ≤ 1 := by
    have := pow_anti (Rat.le_of_lt hs0) hs1 (Nat.zero_le (m - 1)); simpa using this
  refine ⟨s ^ (m - 1), List.replicate (m - 1) (s ^ (k - m + 1)), ⟨by simp; omega, ht0, ht1,
    fun η hη => ?_, ?_⟩, ?_⟩
  · rw [List.eq_of_mem_replicate hη]; exact ⟨hη0, by grind⟩
  · rw [prod_congr (g := fun _ => s ^ (k - m + 1)) fun η hη => List.eq_of_mem_replicate hη,
      prod_const, List.length_replicate, ← pow_mul', ← pow_mul', Nat.mul_comm]
  · unfold gain
    rw [sum_congr (g := fun _ => s ^ (k - m + 1) / (1 + s ^ (k - m + 1)))
      fun η hη => by rw [List.eq_of_mem_replicate hη], sum_const, List.length_replicate]
    generalize s ^ (k - m + 1) = η at *
    generalize s ^ (m - 1) = t at *
    have h1 : η / (1 + η) ≤ η := by
      rw [div_le_iff' (by grind)]
      have := Rat.mul_nonneg (Rat.le_of_lt hη0) (Rat.le_of_lt hη0); grind
    have h2 : 0 ≤ η / (1 + η) := div_nonneg' (Rat.le_of_lt hη0) (by grind)
    generalize η / (1 + η) = x at *
    generalize ((m - 1 : Nat) : Rat) = r at *
    have h3 := Rat.mul_nonneg hr0 (b := s - x) (by grind)
    have h4 := Rat.mul_nonneg (Rat.mul_nonneg hr0 h2) (b := 1 - t) (by grind)
    grind

/-- For `2 ≤ m ≤ k` the value `1 - 1 / m` is approached from below. -/
theorem approach_one_sub_inv (hk : 3 ≤ k) {m : Nat} (hm : 2 ≤ m) (hmk : m ≤ k) {b : Rat}
    (hb : b < 1 - 1 / (m : Rat)) : ∃ a, Realizable k m a ∧ b < a := by
  have hm' : (2 : Rat) ≤ m := by exact_mod_cast hm
  -- leave room below `m`
  have hb1 : 0 < 1 - b := by
    have := div_pos' (a := 1) (b := (m : Rat)) (by decide) (by grind); grind
  have hgap : 0 < (m : Rat) - 1 / (1 - b) := by
    have h1 : 1 / (m : Rat) < 1 - b := by grind
    rw [div_lt_iff' (by grind)] at h1
    have : 1 / (1 - b) < m := by rw [div_lt_iff' hb1]; grind
    grind
  obtain ⟨t, ηs, hA, hg⟩ := small_gain k hm hgap
  refine lower_law hk hm hmk hA ?_
  have h2 : 1 / (1 - b) < (m : Rat) + gain t ηs := by grind
  have h3 : 0 < 1 / (1 - b) := div_pos' (by decide) hb1
  rw [div_lt_iff' hb1] at h2
  have : 1 / ((m : Rat) + gain t ηs) < 1 - b := by rw [div_lt_iff' (by grind)]; grind
  grind

/-- **The linear range.** For `k ≥ 3` and `k + 2 ≤ 2 m ≤ 2 k`, the unattained least upper bound for
`m` terms is exactly `1 - 1 / m`. -/
theorem linear_range (hk : 3 ≤ k) {m : Nat} (h2 : k + 2 ≤ 2 * m) (hmk : m ≤ k) :
    IsUnattainedSup k m (1 - 1 / (m : Rat)) := by
  refine ⟨fun a ha => ?_, fun b hb => approach_one_sub_inv hk (by omega) hmk hb⟩
  by_cases h : m < k
  · exact upper_law_zero hk h h2 ha
  · have : m = k := by omega
    subst this; exact realizable_lt hk ha

/-- **Saturation.** From `k` terms onward the unattained least upper bound is `1 - 1 / k`. -/
theorem saturated_range (hk : 3 ≤ k) {m : Nat} (hkm : k ≤ m) :
    IsUnattainedSup k m (1 - 1 / (k : Rat)) := by
  refine ⟨fun a ha => realizable_lt hk ha, fun b hb => ?_⟩
  obtain ⟨a, ha, hlt⟩ := approach_one_sub_inv hk (by omega) (Nat.le_refl k) hb
  exact ⟨a, ha.mono hkm, hlt⟩

/-- **One term.** A single reversible matrix equals a balanced cycle only at `a = 1/2`. -/
theorem one_term (hk : 3 ≤ k) {a : Rat} : Realizable k 1 a ↔ a = 1 / 2 := by
  constructor
  · intro h
    obtain ⟨w, u, hw, h1, hrow, hcol⟩ := h.rows hk
    have e1 : w 0 = 1 := by rw [fsum_succ] at h1; simp at h1; grind
    have e2 : ∀ i, u 0 i = 1 - a := fun i => by
      have := hcol i; rw [fsum_succ] at this; simp [e1] at this; grind
    have := (hrow 0 (by rw [e1]; decide)).const hk e2
    grind
  · intro h
    have := realizable_of_odds hk (m := 1) (w := fun _ => 1) (z := fun _ _ => 1) (d := 1 / 2)
      (fun _ => by decide) (by rw [fsum_const]; simp) (fun _ _ => by decide)
      (fun _ => by rw [fprod_const, one_pow']) (fun _ => by rw [fsum_const]; simp; grind)
    have e : a = 1 - 1 / 2 := by grind
    rw [e]; exact this

/-! ## Two terms -/

/-- The defining polynomial of the two-term value, with `n = k - 1`. -/
def rankTwoPoly (n : Nat) (s : Rat) : Rat := (n : Rat) * s ^ (n - 1) + ((n : Rat) - 1) * s ^ n

theorem adm_two {t : Rat} {ηs : List Rat} (hk : 3 ≤ k) (h : Adm k 2 t ηs) :
    ηs = [t ^ (k - 1)] := by
  have h1 := h.len
  have h2 := h.prod_eq
  match ηs, h1, h2 with
  | [η], _, h2 =>
    have : k - 2 + 1 = k - 1 := by omega
    simp only [prod_cons, prod_nil, this] at h2
    rw [show η = t ^ (k - 1) by grind]

theorem gain_two {t : Rat} (ht : 0 < t) (n : Nat) :
    gain t [t ^ n] = (t - t ^ n) / (1 + t ^ n) := by
  have := pow_pos' ht n
  unfold gain
  simp only [sum_cons, sum_nil]
  grind

/-- **Two terms, upper half.** If `s > 0` and `n s^(n-1) + (n - 1) s^n ≥ 1` with `n = k - 1`, then
every two-term mixture has `a < 1 - 1 / (2 + (n - 1) s / n)`. -/
theorem two_term_upper (hk : 3 ≤ k) {s : Rat} (hs : 0 < s) (hp : 1 ≤ rankTwoPoly (k - 1) s)
    {a : Rat} (h : Realizable k 2 a) :
    a < 1 - 1 / (2 + ((k - 1 : Nat) - 1 : Rat) * s / (k - 1 : Nat)) := by
  by_cases hk2 : k = 2
  · omega
  have hn : (2 : Rat) ≤ (k - 1 : Nat) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
  have hc : 0 < ((k - 1 : Nat) - 1 : Rat) * s / (k - 1 : Nat) :=
    div_pos' (Rat.mul_pos (by grind) hs) (by grind)
  refine upper_law hk (Nat.le_refl 2) (by omega) hc (fun t ηs hA => ?_) h
  have ht := hA.pos
  rw [adm_two hk hA, gain_two ht]
  unfold rankTwoPoly at hp
  obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
  rw [hj] at hp hn hc ⊢
  have hT := pow_pos' ht (j + 1)
  have hS := pow_pos' hs j
  have tang := pow_tangent (Rat.le_of_lt hs) (Rat.le_of_lt ht) j
  rw [div_le_iff' (by grind)]
  rw [show j + 1 - 1 = j by omega] at hp
  rw [Rat.pow_succ s j] at hp tang
  have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by push_cast; rfl
  rw [hcast] at hp hn hc ⊢
  generalize t ^ (j + 1) = T at *
  generalize s ^ j = S at *
  generalize (j : Rat) = r at *
  have hc' : (r + 1 - 1) * s / (r + 1) * (r + 1) = r * s := by grind
  generalize (r + 1 - 1) * s / (r + 1) = c at *
  -- multiply by `(r + 1) S > 0` and compare
  have hrs : 0 < (r + 1) * S := Rat.mul_pos (by grind) hS
  have h3 : (r + 1) * S * c = r * (S * s) := by
    have : (r + 1) * S * c = S * (c * (r + 1)) := by grind
    rw [this, hc']; grind
  have h1 := Rat.mul_nonneg (Rat.le_of_lt hT) (b := (1 + c) * ((r + 1) * S) - 1) (by grind)
  apply Classical.byContradiction
  intro hn'
  have h2 := Rat.mul_pos hrs (b := t - T - c * (1 + T)) (by grind)
  grind

/-- **Two terms, lower half.** If `0 < s ≤ 1` and `n s^(n-1) + (n - 1) s^n ≤ 1`, then two-term
mixtures approach or pass `1 - 1 / (2 + (n - 1) s / n)`. -/
theorem two_term_lower (hk : 3 ≤ k) {s : Rat} (hs : 0 < s) (hs1 : s ≤ 1)
    (hp : rankTwoPoly (k - 1) s ≤ 1) {b : Rat}
    (hb : b < 1 - 1 / (2 + ((k - 1 : Nat) - 1 : Rat) * s / (k - 1 : Nat))) :
    ∃ a, Realizable k 2 a ∧ b < a := by
  have hn : (2 : Rat) ≤ (k - 1 : Nat) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
  have hη := pow_pos' hs (k - 1)
  have hη1 : s ^ (k - 1) ≤ 1 := by
    have := pow_anti (Rat.le_of_lt hs) hs1 (Nat.zero_le (k - 1)); simpa using this
  have hA : Adm k 2 s [s ^ (k - 1)] := by
    refine ⟨by simp, hs, hs1, by simp; exact ⟨hη, hη1⟩, ?_⟩
    simp only [prod_cons, prod_nil, show k - 2 + 1 = k - 1 by omega]; grind
  have hc : 0 < ((k - 1 : Nat) - 1 : Rat) * s / (k - 1 : Nat) :=
    div_pos' (Rat.mul_pos (by grind) hs) (by grind)
  have hle : ((k - 1 : Nat) - 1 : Rat) * s / (k - 1 : Nat) ≤ gain s [s ^ (k - 1)] := by
    rw [gain_two hs, le_div_iff' (by grind)]
    unfold rankTwoPoly at hp
    obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
    rw [hj] at hp hn ⊢
    rw [show j + 1 - 1 = j by omega] at hp
    rw [Rat.pow_succ s j] at hp ⊢
    have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by push_cast; rfl
    rw [hcast] at hp hn ⊢
    generalize s ^ j = S at *
    generalize (j : Rat) = r at *
    have e : (r + 1 - 1) * s / (r + 1) * (1 + S * s) = r * s * (1 + S * s) / (r + 1) := by grind
    rw [e, div_le_iff' (by grind)]
    have := Rat.mul_nonneg (Rat.le_of_lt hs) (b := 1 - ((r + 1) * S + (r + 1 - 1) * (S * s)))
      (by grind)
    grind
  refine lower_law hk (Nat.le_refl 2) (by omega) hA ?_
  generalize ((k - 1 : Nat) - 1 : Rat) * s / (k - 1 : Nat) = c at *
  generalize gain s [s ^ (k - 1)] = g at *
  have h2 : ((2 : Nat) : Rat) = 2 := rfl
  rw [h2]
  have h1 : 1 / (2 + g) ≤ 1 / (2 + c) := by
    rw [div_le_iff' (by grind)]
    have e : 1 / (2 + c) * (2 + g) = (2 + g) / (2 + c) := by grind
    rw [e, le_div_iff' (by grind)]; grind
  grind

end

end RevPolytope
