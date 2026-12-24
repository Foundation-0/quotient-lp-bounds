import SimplexCurl.Curl

/-!
# Symmetric kernels divided by row weights

`scaleRows B d` divides row `i` of `B` by `d i`. Row normalization is the case
`d = rowSum B`. Most results hold for any nonzero row weights.
-/

namespace SimplexCurl

variable {n : Nat}

def rowSum (B : Mat n) (i : Fin n) : Rat := sum (B i)

def scaleRows (B : Mat n) (d : Vec n) : Mat n := fun i j => B i j / d i

def rowNormalize (B : Mat n) : Mat n := scaleRows B (rowSum B)

/-- The exact curl of a row-scaled symmetric kernel. -/
theorem curl_scaleRows (B : Mat n) (hB : IsSymm B) (d : Vec n) (i j k : Fin n) :
    curl (scaleRows B d) i j k =
      B i j * (1 / d i - 1 / d j) + B j k * (1 / d j - 1 / d k) + B k i * (1 / d k - 1 / d i) := by
  have h1 := hB i j; have h2 := hB j k; have h3 := hB k i
  unfold curl scaleRows; simp only [Rat.div_def]; grind

/-- Two differences explain the curl. This drives the ordering result below. -/
theorem curl_scaleRows_two_step (B : Mat n) (hB : IsSymm B) (d : Vec n) (i j k : Fin n) :
    curl (scaleRows B d) i j k =
      (B i j - B i k) * (1 / d i - 1 / d j) + (B j k - B i k) * (1 / d j - 1 / d k) := by
  rw [curl_scaleRows B hB]; have h3 := hB k i; grind

/-- Undoing the row weights restores symmetry, for every single symmetric kernel. -/
theorem weighted_scaleRows (B : Mat n) (d : Vec n) (hd : ∀ i, d i ≠ 0) (i j : Fin n) :
    d i * scaleRows B d i j = B i j := by
  have := hd i; unfold scaleRows; grind

theorem scaleRows_reversible (B : Mat n) (hB : IsSymm B) (d : Vec n) (hd : ∀ i, d i ≠ 0) :
    IsSymm (fun i j => d i * scaleRows B d i j) := by
  intro i j; simp only [weighted_scaleRows B d hd]; exact hB i j

/-! ## Exact form of the zero-curl kernels -/

/-- Zero curl means `B i j` times the gap in inverse weight is a gap in some potential `a`. -/
theorem zeroCurl_scaleRows_iff (B : Mat n) (hB : IsSymm B) (d : Vec n) :
    ZeroCurl (scaleRows B d) ↔ ∃ a : Vec n, ∀ i j, B i j * (1 / d i - 1 / d j) = a i - a j := by
  rw [zeroCurl_iff_coboundary]
  have : ∀ i j, scaleRows B d i j - scaleRows B d j i = B i j * (1 / d i - 1 / d j) :=
    fun i j => by have := hB i j; unfold scaleRows; simp only [Rat.div_def]; grind
  simp only [this]

theorem inv_ne_of_ne {x y : Rat} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≠ y) : 1 / x - 1 / y ≠ 0 := by
  grind

/-- Divided-difference form. Where two weights differ, the kernel entry is forced to be
the slope of `a` against inverse weight. Where they agree, `a` agrees and the entry is free. -/
theorem zeroCurl_iff_dividedDifference (B : Mat n) (hB : IsSymm B) (d : Vec n)
    (hd : ∀ i, d i ≠ 0) :
    ZeroCurl (scaleRows B d) ↔ ∃ a : Vec n, ∀ i j,
      (d i = d j → a i = a j) ∧
      (d i ≠ d j → B i j = (a i - a j) / (1 / d i - 1 / d j)) := by
  rw [zeroCurl_scaleRows_iff B hB]
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, fun i j => ⟨fun e => ?_, fun e => ?_⟩⟩
    · have := h i j; rw [e] at this; grind
    · have h1 := h i j; have h2 := inv_ne_of_ne (hd i) (hd j) e
      generalize 1 / d i - 1 / d j = t at *; grind
  · rintro ⟨a, h⟩
    refine ⟨a, fun i j => ?_⟩
    by_cases e : d i = d j
    · have := (h i j).1 e; rw [e]; grind
    · have h1 := (h i j).2 e; have h2 := inv_ne_of_ne (hd i) (hd j) e
      generalize 1 / d i - 1 / d j = t at *; grind

/-! ## Families with zero curl -/

theorem zeroCurl_of_constant_weight (B : Mat n) (hB : IsSymm B) (d : Vec n)
    (h : ∀ i j, d i = d j) : ZeroCurl (scaleRows B d) := by
  intro i j k; rw [curl_scaleRows B hB, h i k, h j k]; grind

theorem rowSum_rankOne (c : Vec n) (i : Fin n) :
    rowSum (fun i j => c i * c j) i = c i * sum c := by
  unfold rowSum; rw [sum_mul_left]

/-- Rank-one kernels have zero curl after row normalization, for any weights `c`. -/
theorem zeroCurl_rankOne (c : Vec n) (hc : ∀ i, 0 < c i) :
    ZeroCurl (rowNormalize (fun i j => c i * c j)) := by
  have : ∀ i j, rowNormalize (fun i j => c i * c j) i j = c j / sum c := fun i j => by
    unfold rowNormalize scaleRows
    rw [rowSum_rankOne]
    have h1 : c i ≠ 0 := by have := hc i; grind
    have h2 : sum c ≠ 0 := by
      have := le_sum c (fun l => by have := hc l; grind) i
      have := hc i; grind
    grind
  intro i j k; unfold curl; simp only [this]; grind

/-- One value off the diagonal, anything on the diagonal. -/
theorem zeroCurl_of_constant_offDiagonal (B : Mat n) (hB : IsSymm B) (d : Vec n) (s : Rat)
    (h : ∀ i j, i ≠ j → B i j = s) : ZeroCurl (scaleRows B d) := by
  rw [zeroCurl_scaleRows_iff B hB]
  refine ⟨fun i => s * (1 / d i), fun i j => ?_⟩
  by_cases e : i = j
  · subst e; grind
  · rw [h i j e]; grind

/-- Entries proportional to a sum of inverse weights. -/
theorem zeroCurl_of_inverse_sum (B : Mat n) (hB : IsSymm B) (d : Vec n) (s : Rat)
    (h : ∀ i j, i ≠ j → B i j = s * (1 / d i + 1 / d j)) : ZeroCurl (scaleRows B d) := by
  rw [zeroCurl_scaleRows_iff B hB]
  refine ⟨fun i => s * ((1 / d i) * (1 / d i)), fun i j => ?_⟩
  by_cases e : i = j
  · subst e; grind
  · rw [h i j e]; grind

/-- Every positive profile of inverse row sums is reached, up to one common factor, by a
strictly positive symmetric kernel whose row-normalized form has zero curl. -/
theorem exists_zeroCurl_with_profile (r : Vec n) (hr : ∀ i, 0 < r i) :
    ∃ (B : Mat n) (s : Rat), IsSymm B ∧ (∀ i j, 0 < B i j) ∧ 0 < s ∧
      (∀ i, rowSum B i = s / r i) ∧ (∀ i j, i ≠ j → B i j = r i + r j) ∧
      ZeroCurl (rowNormalize B) := by
  let off : Vec n := fun i => sum fun j => if j = i then 0 else r i + r j
  have hoff : ∀ i, 0 ≤ off i := fun i => sum_nonneg _ fun j => by
    have := hr i; have := hr j; split <;> grind
  have hterm : ∀ i, 0 ≤ r i * off i := fun i =>
    Rat.mul_nonneg (by have := hr i; grind) (hoff i)
  let s : Rat := sum (fun i => r i * off i) + 1
  have hs : ∀ i, r i * off i < s := fun i => by
    have := le_sum (fun i => r i * off i) hterm i
    show _ < sum (fun i => r i * off i) + 1
    grind
  have hspos : 0 < s := by
    have := sum_nonneg (fun i => r i * off i) hterm
    show 0 < sum (fun i => r i * off i) + 1
    grind
  let B : Mat n := fun i j => if j = i then s / r i - off i else r i + r j
  have hsymm : IsSymm B := by
    intro i j
    show (if j = i then _ else _) = (if i = j then _ else _)
    by_cases e : i = j
    · subst e; rfl
    · have e' : ¬ j = i := fun h => e h.symm
      simp only [e, e', ite_false]; grind
  have hrow : ∀ i, rowSum B i = s / r i := fun i => by
    have : rowSum B i =
        sum (fun j => (if j = i then s / r i - off i else 0) +
          (if j = i then 0 else r i + r j)) :=
      sum_congr fun j => by
        show (if j = i then _ else _) = _
        split <;> grind
    rw [this, sum_add, sum_pick i (fun _ => s / r i - off i)]
    show s / r i - off i + off i = _
    grind
  have hoffd : ∀ i j, i ≠ j → B i j = r i + r j := fun i j e => by
    have e' : ¬ j = i := fun h => e h.symm
    show (if j = i then _ else _) = _
    simp only [e', ite_false]
  refine ⟨B, s, hsymm, fun i j => ?_, hspos, hrow, hoffd, ?_⟩
  · by_cases e : i = j
    · subst e
      show 0 < (if i = i then _ else _)
      simp only [ite_true]
      have h1 := hs i; have h2 := hr i
      have h3 : off i < s / r i := by
        rw [Rat.lt_div_iff h2]; grind
      grind
    · rw [hoffd i j e]; have := hr i; have := hr j; grind
  · refine zeroCurl_of_inverse_sum B hsymm _ s fun i j e => ?_
    rw [hoffd i j e, hrow, hrow]
    have := hr i; have := hr j
    grind

/-! ## Two values off the diagonal: a complete classification -/

/-- If a kernel takes only two values off the diagonal, its row-scaled form has zero curl
exactly when the weights agree across every pair with the first value, or across every
pair with the second value. For a simple graph this says: a disjoint union of regular
graphs, or a join of regular graphs. -/
theorem zeroCurl_twoValued_iff (B : Mat n) (hB : IsSymm B) (d : Vec n) (hd : ∀ i, d i ≠ 0)
    (s t : Rat) (hst : s ≠ t) (h2 : ∀ i j, i ≠ j → B i j = s ∨ B i j = t) :
    ZeroCurl (scaleRows B d) ↔
      (∀ i j, i ≠ j → B i j = s → d i = d j) ∨ (∀ i j, i ≠ j → B i j = t → d i = d j) := by
  have inv_inj : ∀ i j, 1 / d i = 1 / d j → d i = d j := fun i j e =>
    Classical.byContradiction fun hne => inv_ne_of_ne (hd i) (hd j) hne (by grind)
  rw [zeroCurl_scaleRows_iff B hB]
  constructor
  · rintro ⟨a, h⟩
    -- `p` agrees across pairs of value `s`, `q` across pairs of value `t`.
    let p : Vec n := fun i => a i - s * (1 / d i)
    let q : Vec n := fun i => a i - t * (1 / d i)
    have hpq : ∀ i j, p i = p j ∨ q i = q j := fun i j => by
      by_cases e : i = j
      · left; rw [e]
      · have := h i j
        rcases h2 i j e with v | v <;> rw [v] at this
        · left; show a i - s * (1 / d i) = a j - s * (1 / d j); grind
        · right; show a i - t * (1 / d i) = a j - t * (1 / d j); grind
    have both : ∀ i j, p i = p j → q i = q j → d i = d j := fun i j e1 e2 => by
      have e1' : a i - s * (1 / d i) = a j - s * (1 / d j) := e1
      have e2' : a i - t * (1 / d i) = a j - t * (1 / d j) := e2
      have : (s - t) * (1 / d i - 1 / d j) = 0 := by grind
      exact inv_inj i j (by
        have hst' : s - t ≠ 0 := by grind
        generalize 1 / d i = x at *; generalize 1 / d j = y at *; grind)
    have ps : ∀ i j, i ≠ j → B i j = s → p i = p j := fun i j _ v => by
      have := h i j; rw [v] at this
      show a i - s * (1 / d i) = a j - s * (1 / d j); grind
    have qt : ∀ i j, i ≠ j → B i j = t → q i = q j := fun i j _ v => by
      have := h i j; rw [v] at this
      show a i - t * (1 / d i) = a j - t * (1 / d j); grind
    by_cases hq : ∀ i j, q i = q j
    · exact Or.inl fun i j e v => both i j (ps i j e v) (hq i j)
    · by_cases hp : ∀ i j, p i = p j
      · exact Or.inr fun i j e v => both i j (hp i j) (qt i j e v)
      · exfalso
        simp only [Classical.not_forall] at hp hq
        obtain ⟨i, j, hij⟩ := hp
        obtain ⟨k, l, hkl⟩ := hq
        have a1 := hpq i j; have a2 := hpq k l; have a3 := hpq i k
        have a4 := hpq i l; have a5 := hpq j k; have a6 := hpq j l
        grind
  · have go : ∀ u v : Rat, (∀ i j, i ≠ j → B i j = u ∨ B i j = v) →
        (∀ i j, i ≠ j → B i j = u → d i = d j) →
        ∃ a : Vec n, ∀ i j, B i j * (1 / d i - 1 / d j) = a i - a j := fun u v huv hu =>
      ⟨fun i => v * (1 / d i), fun i j => by
        by_cases e : i = j
        · subst e; grind
        · rcases huv i j e with w | w
          · rw [hu i j e w]; grind
          · rw [w]; grind⟩
    rintro (h | h)
    · exact go s t h2 h
    · exact go t s (fun i j e => (h2 i j e).symm) h

/-! ## Kernels that fall off with distance -/

theorem inv_antitone {x y : Rat} (hx : 0 < x) (h : x ≤ y) : 0 ≤ 1 / x - 1 / y := by
  have hy : 0 < y := by grind
  have e : 1 / x - 1 / y = (y - x) * (x⁻¹ * y⁻¹) := by grind
  rw [e]
  have h1 := Rat.inv_pos.mpr hx; have h2 := Rat.inv_pos.mpr hy
  exact Rat.mul_nonneg (by grind) (Rat.mul_nonneg (by grind) (by grind))

theorem zero_of_mul_zero {c x : Rat} (hc : 0 < c) (h : c * x = 0) : x = 0 := by grind

/-- Suppose the direct link `i, k` is weaker than both links through `j`, and the weight of
`j` lies between the other two. Then the curl is zero only if all three weights agree. -/
theorem curl_eq_zero_iff_of_weak_direct_link (B : Mat n) (hB : IsSymm B) (d : Vec n)
    (hd : ∀ i, 0 < d i) (i j k : Fin n) (h1 : B i k < B i j) (h2 : B i k < B j k)
    (hij : d i ≤ d j) (hjk : d j ≤ d k) :
    curl (scaleRows B d) i j k = 0 ↔ d i = d j ∧ d j = d k := by
  rw [curl_scaleRows_two_step B hB]
  have g1 := inv_antitone (hd i) hij
  have g2 := inv_antitone (hd j) hjk
  constructor
  · intro h
    have c1 : 0 < B i j - B i k := by grind
    have c2 : 0 < B j k - B i k := by grind
    have m1 := Rat.mul_nonneg (Rat.le_of_lt c1) g1
    have m2 := Rat.mul_nonneg (Rat.le_of_lt c2) g2
    have z1 := zero_of_mul_zero c1 (x := 1 / d i - 1 / d j) (by grind)
    have z2 := zero_of_mul_zero c2 (x := 1 / d j - 1 / d k) (by grind)
    have ni := hd i; have nj := hd j; have nk := hd k
    exact ⟨Classical.byContradiction fun e => inv_ne_of_ne (by grind) (by grind) e z1,
      Classical.byContradiction fun e => inv_ne_of_ne (by grind) (by grind) e z2⟩
  · rintro ⟨e1, e2⟩; rw [e1, e2]; grind

/-! ## Three sites with no self-weight -/

/-- Three sites, link weights `x = B 0 1`, `y = B 0 2`, `z = B 1 2`, zero diagonal. -/
def hollow (x y z : Rat) : Mat 3 := fun i j =>
  if i = j then 0 else if i.val + j.val = 1 then x else if i.val + j.val = 2 then y else z

theorem hollow_symm (x y z : Rat) : IsSymm (hollow x y z) := by
  intro i j; unfold hollow
  rw [Nat.add_comm j.val i.val]
  by_cases e : i = j
  · subst e; rfl
  · have e' : ¬ j = i := fun h => e h.symm
    simp only [e, e', ite_false]

/-- The curl factors completely. -/
theorem hollow_curl (x y z : Rat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    curl (rowNormalize (hollow x y z)) 0 1 2 =
      -((x - y) * (y - z) * (z - x)) / ((x + y) * (y + z) * (z + x)) := by
  have r0 : rowSum (hollow x y z) 0 = x + y := by
    simp [rowSum, sum, hollow]; try grind
  have r1 : rowSum (hollow x y z) 1 = x + z := by
    simp [rowSum, sum, hollow]; try grind
  have r2 : rowSum (hollow x y z) 2 = y + z := by
    simp [rowSum, sum, hollow]; try grind
  have b01 : hollow x y z 0 1 = x := by simp [hollow]
  have b12 : hollow x y z 1 2 = z := by simp [hollow]
  have b20 : hollow x y z 2 0 = y := by simp [hollow]
  unfold rowNormalize
  rw [curl_scaleRows _ (hollow_symm x y z), r0, r1, r2, b01, b12, b20]
  have h1 : x + y ≠ 0 := by grind
  have h2 : y + z ≠ 0 := by grind
  have h3 : x + z ≠ 0 := by grind
  grind

/-- Zero curl forces two of the three links to be equal. -/
theorem hollow_curl_eq_zero_iff (x y z : Rat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    curl (rowNormalize (hollow x y z)) 0 1 2 = 0 ↔ x = y ∨ y = z ∨ z = x := by
  rw [hollow_curl x y z hx hy hz]
  have h1 : x + y ≠ 0 := by grind
  have h2 : y + z ≠ 0 := by grind
  have h3 : z + x ≠ 0 := by grind
  grind

end SimplexCurl
