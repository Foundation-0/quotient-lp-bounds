import RevPolytope.CycleRows

/-!
# The selected-column inequality

Let `u` be a balanced row with all entries strictly between zero and one. Split the columns into a
part `C` that contains a largest entry `M`, and the rest. This file bounds the deficit
`1 - ∑_C u` by the entries outside `C`. The constant is the value of an explicit family of
admissible pairs `(t, η)`. The proof uses the arithmetic-geometric mean inequality for powers and
one merging inequality for products. No roots, limits or derivatives are used.
-/

namespace RevPolytope

/-- The tangent inequality for powers: `(n + 1) aⁿ b ≤ bⁿ⁺¹ + n aⁿ⁺¹`. -/
theorem pow_tangent {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : Nat) :
    ((n : Rat) + 1) * a ^ n * b ≤ b ^ (n + 1) + n * a ^ (n + 1) := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have h1 := Rat.mul_nonneg hb (b := b ^ (n + 1) + n * a ^ (n + 1) - ((n : Rat) + 1) * a ^ n * b)
      (by grind)
    have hn : (0 : Rat) ≤ (n : Rat) + 1 := by exact_mod_cast Nat.zero_le (n + 1)
    have hp : 0 ≤ a ^ n := by
      rcases Rat.le_iff_lt_or_eq.1 ha with h | h
      · exact Rat.le_of_lt (pow_pos' h n)
      · subst h; cases n with
        | zero => simp; decide
        | succ n => rw [Rat.pow_succ, Rat.mul_zero]; exact Rat.le_refl
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg hn hp) (sq_nonneg' (b - a))
    push_cast
    simp only [Rat.pow_succ] at *
    generalize a ^ n = x at *
    generalize b ^ n = y at *
    generalize (n : Rat) = r at *
    grind

theorem pow_nonneg' {a : Rat} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => simp; decide
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih ha

theorem pow_le_pow' {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mul_le_mul' ih h (pow_nonneg' ha n) (by grind)

theorem pow_lt_pow' {a b : Rat} (ha : 0 ≤ a) (h : a < b) {n : Nat} (hn : 0 < n) :
    a ^ n < b ^ n := by
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Rat.pow_succ, Rat.pow_succ]
  have h1 := pow_le_pow' ha (Rat.le_of_lt h) n
  have h2 := pow_pos' (K := b) (by grind) n
  have h3 := Rat.mul_nonneg (a := b ^ n - a ^ n) (b := a) (by grind) ha
  have h4 := Rat.mul_pos h2 (b := b - a) (by grind)
  grind

/-- Powers of a number in `[0, 1]` decrease. -/
theorem pow_anti {a : Rat} (h0 : 0 ≤ a) (h1 : a ≤ 1) {m n : Nat} (h : m ≤ n) : a ^ n ≤ a ^ m := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Rat.le_refl
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; exact Rat.le_refl
    · have h2 := ih (by omega)
      have h3 := Rat.mul_nonneg (pow_nonneg' h0 n) (b := 1 - a) (by grind)
      rw [Rat.pow_succ]; grind

section
variable {α : Type _}

/-- The arithmetic-geometric mean inequality in power form. -/
theorem amgm (l : List α) {z : α → Rat} (hz : ∀ x, x ∈ l → 0 ≤ z x) :
    prod l z ≤ (sum l z / l.length) ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := ih fun y hy => hz y (by simp [hy])
    have hx := hz x (by simp)
    have hs := sum_nonneg (l := l) (f := z) fun y hy => hz y (by simp [hy])
    have hn : (0 : Rat) ≤ l.length := by exact_mod_cast Nat.zero_le _
    simp only [prod_cons, sum_cons, List.length_cons]
    push_cast
    have hsn : (l.length : Rat) * (sum l z / l.length) = sum l z := by
      cases l with
      | nil => simp
      | cons y l =>
        have : (0 : Rat) < ((y :: l).length : Rat) := by
          exact_mod_cast (show 0 < (y :: l).length by simp)
        grind
    have ha : 0 ≤ sum l z / l.length := div_nonneg' hs hn
    generalize sum l z / l.length = a at *
    generalize sum l z = s at *
    generalize l.length = n at *
    have hb : 0 ≤ (z x + s) / ((n : Rat) + 1) := div_nonneg' (by grind) (by grind)
    have hbe : ((n : Rat) + 1) * ((z x + s) / ((n : Rat) + 1)) = z x + s := by grind
    have ht := pow_tangent ha hb n
    generalize (z x + s) / ((n : Rat) + 1) = b at *
    have h2 := Rat.mul_nonneg hx (b := a ^ n - prod l z) (by grind)
    have e : ((n : Rat) + 1) * a ^ n * b = a ^ n * (z x + n * a) := by grind
    rw [e, Rat.pow_succ a n] at ht
    grind

/-- Merging factors `ρ + s` with `ρ ≤ 1` into one. -/
theorem prod_merge (l : List α) {ρ : α → Rat} {s : Rat} (hs : 0 ≤ s)
    (hρ : ∀ x, x ∈ l → 0 ≤ ρ x ∧ ρ x ≤ 1) : ∀ {p : Rat}, 0 ≤ p → p ≤ 1 →
    (p + s) * prod l (fun x => ρ x + s) ≤ (1 + s) ^ l.length * (p * prod l ρ + s) := by
  induction l with
  | nil => intro p _ _; simp
  | cons x l ih =>
    intro p h0 h1
    obtain ⟨r0, r1⟩ := hρ x (by simp)
    have h2 := ih (fun y hy => hρ y (by simp [hy])) (p := p * ρ x) (Rat.mul_nonneg h0 r0)
      (by have := Rat.mul_nonneg h0 (b := 1 - ρ x) (by grind); grind)
    have h3 : (p + s) * (ρ x + s) ≤ (1 + s) * (p * ρ x + s) := by
      have := Rat.mul_nonneg hs (Rat.mul_nonneg (a := 1 - p) (b := 1 - ρ x) (by grind) (by grind))
      grind
    have h4 : 0 ≤ prod l fun x => ρ x + s := prod_nonneg fun y hy => by
      have := (hρ y (by simp [hy])).1; grind
    have h5 := Rat.mul_nonneg (a := (1 + s) * (p * ρ x + s) - (p + s) * (ρ x + s)) (by grind) h4
    have h6 := Rat.mul_nonneg (a := 1 + s) (by grind)
      (b := (1 + s) ^ l.length * (p * ρ x * prod l ρ + s) -
        (p * ρ x + s) * prod l (fun x => ρ x + s)) (by grind)
    simp only [prod_cons, List.length_cons, Rat.pow_succ]
    grind

/-- The mean `τ` of the normalized entries `z = ρ (1 + t) / (ρ + t)` controls the product of `ρ`. -/
theorem mean_bound {l : List α} (hl : l ≠ []) {ρ z : α → Rat} {t s : Rat} (ht : 0 < t)
    (hts : t ≤ s) (hρ : ∀ x, x ∈ l → 0 < ρ x ∧ ρ x ≤ 1)
    (hz : ∀ x, x ∈ l → z x * (ρ x + t) = ρ x * (1 + t)) :
    prod l ρ * (1 + s) ≤ (sum l z / l.length) ^ l.length * (prod l ρ + s) := by
  have hz0 : ∀ x, x ∈ l → 0 < z x := fun x hx => by
    obtain ⟨h1, _⟩ := hρ x hx
    have h2 := hz x hx
    have h3 := Rat.mul_pos h1 (b := 1 + t) (by grind)
    have h4 : z x = ρ x * (1 + t) / (ρ x + t) := by grind
    rw [h4]; exact div_pos' h3 (by grind)
  have hterm : ∀ x, x ∈ l → ρ x * (1 + s) ≤ z x * (ρ x + s) := fun x hx => by
    obtain ⟨h1, h2⟩ := hρ x hx
    have h3 := hz x hx
    have h4 : z x = ρ x * (1 + t) / (ρ x + t) := by grind
    have h5 : z x * (ρ x + s) = ρ x * (1 + t) * (ρ x + s) / (ρ x + t) := by rw [h4]; grind
    rw [h5, le_div_iff' (by grind)]
    have := Rat.mul_nonneg (Rat.le_of_lt h1)
      (Rat.mul_nonneg (a := s - t) (b := 1 - ρ x) (by grind) (by grind))
    grind
  have h1 : prod l (fun x => ρ x * (1 + s)) ≤ prod l (fun x => z x * (ρ x + s)) :=
    prod_le (fun x hx => Rat.mul_nonneg (Rat.le_of_lt (hρ x hx).1) (by grind)) hterm
  rw [prod_mul, prod_mul, prod_const] at h1
  have h2 := amgm l fun x hx => Rat.le_of_lt (hz0 x hx)
  have hR : 0 < prod l ρ := prod_pos fun x hx => (hρ x hx).1
  have h3 : prod l (fun x => ρ x + s) ≤ (1 + s) ^ (l.length - 1) * (prod l ρ + s) := by
    cases l with
    | nil => exact absurd rfl hl
    | cons x l =>
      obtain ⟨r0, r1⟩ := hρ x (by simp)
      have := prod_merge l (s := s) (by grind)
        (fun y hy => ⟨Rat.le_of_lt (hρ y (by simp [hy])).1, (hρ y (by simp [hy])).2⟩)
        (Rat.le_of_lt r0) r1
      simpa using this
  have hlen : l.length = l.length - 1 + 1 := by
    have := List.length_pos_iff.2 hl; omega
  have hT : 0 ≤ (sum l z / l.length) ^ l.length :=
    Rat.le_trans (Rat.le_of_lt (prod_pos hz0)) h2
  have hq : 0 < prod l (fun x => ρ x + s) := prod_pos fun x hx => by
    have := (hρ x hx).1; grind
  have h4 := mul_le_mul' h2 h3 (Rat.le_of_lt (prod_pos hz0)) (Rat.mul_nonneg
    (Rat.le_of_lt (pow_pos' (by grind) _)) (by grind))
  have h5 : prod l ρ * (1 + s) ^ l.length = (1 + s) ^ (l.length - 1) * (prod l ρ * (1 + s)) := by
    rw [show (1 + s) ^ l.length = (1 + s) ^ (l.length - 1 + 1) by rw [← hlen], Rat.pow_succ]
    grind
  generalize (sum l z / l.length) ^ l.length = T at *
  have hc : 0 < (1 + s) ^ (l.length - 1) := pow_pos' (by grind) _
  rw [h5] at h1
  generalize (1 + s) ^ (l.length - 1) = c at *
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_pos hc (b := prod l ρ * (1 + s) - T * (prod l ρ + s)) (by grind)
  grind

end

/-! ## Admissible pairs -/

/-- `t` in `(0, 1]` and a list of odds in `(0, 1]` of length `m - 1` with product `t ^ (k-m+1)`. -/
structure Adm (k m : Nat) (t : Rat) (ηs : List Rat) : Prop where
  len : ηs.length + 1 = m
  pos : 0 < t
  le_one : t ≤ 1
  odds : ∀ η, η ∈ ηs → 0 < η ∧ η ≤ 1
  prod_eq : prod ηs (fun η => η) = t ^ (k - m + 1)

/-- The excess over `m` reached by an admissible pair. -/
def gain (t : Rat) (ηs : List Rat) : Rat := t - (1 + t) * sum ηs fun η => η / (1 + η)

/-- Shrinking one odd makes the product exact and does not decrease the gain. -/
theorem adm_tighten {k m : Nat} {t : Rat} {ηs : List Rat} (hm : 2 ≤ m) (hlen : ηs.length + 1 = m)
    (h0 : 0 < t) (h1 : t ≤ 1) (hη : ∀ η, η ∈ ηs → 0 < η ∧ η ≤ 1)
    (hp : t ^ (k - m + 1) ≤ prod ηs fun η => η) :
    ∃ ηs', Adm k m t ηs' ∧ gain t ηs ≤ gain t ηs' := by
  cases ηs with
  | nil => simp at hlen; omega
  | cons η l =>
    obtain ⟨e0, e1⟩ := hη η (by simp)
    have hl : 0 < prod l fun η => η := prod_pos fun y hy => (hη y (by simp [hy])).1
    have hT := pow_pos' h0 (k - m + 1)
    simp only [prod_cons] at hp
    generalize hTe : t ^ (k - m + 1) = T at *
    generalize hLe : (prod l fun η => η) = L at *
    have hle : T / L ≤ η := by rw [div_le_iff' hl]; exact hp
    have hpos : 0 < T / L := div_pos' hT hl
    refine ⟨T / L :: l, ⟨by simpa using hlen, h0, h1, fun y hy => ?_, ?_⟩, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hpos, by grind⟩
      · exact hη y (by simp [hy])
    · rw [prod_cons, hLe, hTe]; grind
    · unfold gain
      simp only [sum_cons]
      generalize T / L = x at *
      have h2 : x / (1 + x) ≤ η / (1 + η) := by
        rw [div_le_iff' (by grind)]
        have : η / (1 + η) * (1 + x) = η * (1 + x) / (1 + η) := by grind
        rw [this, le_div_iff' (by grind)]; grind
      have := Rat.mul_nonneg (a := 1 + t) (b := η / (1 + η) - x / (1 + x)) (by grind) (by grind)
      grind

section
variable {α : Type _}

/-- **The selected-column inequality for interior rows.** `c` carries a largest entry, `l₁` lists
the other selected columns and `l₂` the remaining ones. With `M = u c`, `t = (1 - M) / M`,
`A = ∑_{l₁} u` and `τ` the mean of `u / M` over `l₂`, either the selected columns already carry
more than one unit, or the deficit is at most `τ` times the gain of an admissible pair. -/
theorem interior_row {k m : Nat} (hm : 2 ≤ m) {c : α} {l₁ l₂ : List α} {u : α → Rat}
    (h₁ : l₁.length + 1 = m) (h₂ : l₂.length = k - m) (hne : l₂ ≠ [])
    (hc : 0 < u c ∧ u c < 1) (hu₁ : ∀ x, x ∈ l₁ → 0 < u x ∧ u x ≤ u c)
    (hu₂ : ∀ x, x ∈ l₂ → 0 < u x ∧ u x ≤ u c)
    (hbal : u c * prod l₁ u * prod l₂ u =
      (1 - u c) * prod l₁ (fun x => 1 - u x) * prod l₂ (fun x => 1 - u x)) :
    ∃ τ, 0 < τ ∧ τ ≤ 1 ∧ sum l₂ u = l₂.length * τ * u c ∧
      (1 < u c + sum l₁ u ∨ ∃ t ηs, Adm k m t ηs ∧
        1 - u c - sum l₁ u ≤ u c * (τ * gain t ηs - (1 - τ) * sum l₁ u)) := by
  obtain ⟨hM0, hM1⟩ := hc
  have hN : (0 : Rat) < l₂.length := by exact_mod_cast List.length_pos_iff.2 hne
  have hzsum : sum l₂ (fun x => u x / u c) = sum l₂ u / u c := sum_div _ _ _
  have hS2 : 0 < sum l₂ u := by
    cases l₂ with
    | nil => exact absurd rfl hne
    | cons x l =>
      have a := (hu₂ x (by simp)).1
      have b := sum_nonneg (l := l) (f := u) fun y hy => Rat.le_of_lt (hu₂ y (by simp [hy])).1
      simp only [sum_cons]; grind
  let τ := sum l₂ (fun x => u x / u c) / l₂.length
  have hτ : τ = sum l₂ (fun x => u x / u c) / l₂.length := rfl
  have hτ0 : 0 < τ := by rw [hτ, hzsum]; exact div_pos' (div_pos' hS2 hM0) hN
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_iff' hN]
    have := sum_le (l := l₂) (f := fun x => u x / u c) (g := fun _ => 1) fun x hx => by
      rw [div_le_iff' hM0]; have := (hu₂ x hx).2; grind
    rw [sum_const] at this; grind
  refine ⟨τ, hτ0, hτ1, by rw [hτ, hzsum]; grind, ?_⟩
  -- a selected entry above one half settles the row
  by_cases hbig : ∃ x, x ∈ l₁ ∧ 1 / 2 < u x
  · obtain ⟨x, hx, hx'⟩ := hbig
    have a1 := le_sum (l := l₁) (f := u) (fun y hy => Rat.le_of_lt (hu₁ y hy).1) hx
    have a2 := (hu₁ x hx).2
    exact Or.inl (by grind)
  have hsmall : ∀ x, x ∈ l₁ → u x ≤ 1 / 2 := fun x hx => by
    apply Classical.byContradiction; intro hn; exact hbig ⟨x, hx, by grind⟩
  right
  have hu1' : ∀ x, x ∈ l₂ → u x < 1 := fun x hx => by have := (hu₂ x hx).2; grind
  -- odds
  have hη : ∀ x, x ∈ l₁ → 0 < u x / (1 - u x) ∧ u x / (1 - u x) ≤ 1 := fun x hx => by
    have a1 := (hu₁ x hx).1
    have a2 := hsmall x hx
    exact ⟨div_pos' a1 (by grind), by rw [div_le_iff' (by grind)]; grind⟩
  have ht0 : 0 < (1 - u c) / u c := div_pos' (by grind) hM0
  have hMt : u c * (1 + (1 - u c) / u c) = 1 := by grind
  let t := (1 - u c) / u c
  have htdef : t = (1 - u c) / u c := rfl
  have hρ : ∀ x, x ∈ l₂ → 0 < t * (u x / (1 - u x)) ∧ t * (u x / (1 - u x)) ≤ 1 := fun x hx => by
    obtain ⟨a1, a2⟩ := hu₂ x hx
    have a3 := hu1' x hx
    refine ⟨Rat.mul_pos ht0 (div_pos' a1 (by grind)), ?_⟩
    have e : t * (u x / (1 - u x)) = (1 - u c) * u x / (u c * (1 - u x)) := by grind
    rw [e, div_le_iff' (Rat.mul_pos hM0 (by grind))]; grind
  have hz : ∀ x, x ∈ l₂ → u x / u c * (t * (u x / (1 - u x)) + t) =
      t * (u x / (1 - u x)) * (1 + t) := fun x hx => by
    have a3 := hu1' x hx
    grind
  -- products
  have hE : prod l₁ (fun x => u x / (1 - u x)) = prod l₁ u / prod l₁ fun x => 1 - u x :=
    prod_div _ _ _
  have hR : prod l₂ (fun x => t * (u x / (1 - u x))) =
      t ^ l₂.length * (prod l₂ u / prod l₂ fun x => 1 - u x) := by
    rw [prod_mul, prod_const, prod_div]
  have hp1 : 0 < prod l₁ fun x => 1 - u x := prod_pos fun x hx => by have := hsmall x hx; grind
  have hp2 : 0 < prod l₂ fun x => 1 - u x := prod_pos fun x hx => by have := hu1' x hx; grind
  have hER : prod l₁ (fun x => u x / (1 - u x)) * prod l₂ (fun x => t * (u x / (1 - u x))) =
      t ^ (l₂.length + 1) := by
    rw [hE, hR, Rat.pow_succ]
    have : prod l₁ u / (prod l₁ fun x => 1 - u x) * (prod l₂ u / prod l₂ fun x => 1 - u x) =
        t := by
      rw [htdef]; grind
    grind
  have hE1 : prod l₁ (fun x => u x / (1 - u x)) ≤ 1 := by
    have := prod_le (l := l₁) (f := fun x => u x / (1 - u x)) (g := fun _ => 1)
      (fun x hx => Rat.le_of_lt (hη x hx).1) fun x hx => (hη x hx).2
    rw [prod_const, one_pow'] at this; exact this
  have hE0 : 0 < prod l₁ (fun x => u x / (1 - u x)) := prod_pos fun x hx => (hη x hx).1
  have hR0 : 0 < prod l₂ (fun x => t * (u x / (1 - u x))) := prod_pos fun x hx => (hρ x hx).1
  have hR1 : t ^ (l₂.length + 1) ≤ prod l₂ (fun x => t * (u x / (1 - u x))) := by
    rw [← hER]
    have := Rat.mul_nonneg (Rat.le_of_lt hR0)
      (b := 1 - prod l₁ (fun x => u x / (1 - u x))) (by grind)
    grind
  -- a majority of the mass is below one half, so `t ≤ 1`
  have ht1 : t ≤ 1 := by
    apply Classical.byContradiction
    intro hn
    have hR2 : prod l₂ (fun x => t * (u x / (1 - u x))) ≤ 1 := by
      have := prod_le (l := l₂) (f := fun x => t * (u x / (1 - u x))) (g := fun _ => 1)
        (fun x hx => Rat.le_of_lt (hρ x hx).1) fun x hx => (hρ x hx).2
      rw [prod_const, one_pow'] at this; exact this
    have := pow_lt_pow' (a := 1) (b := t) (by decide) (by grind) (n := l₂.length + 1) (by omega)
    rw [one_pow'] at this; grind
  have hlen0 : 0 < l₂.length := List.length_pos_iff.2 hne
  -- the mean is at least `t`
  have htτ : t ≤ τ := by
    apply Classical.byContradiction
    intro hn
    have k1 := mean_bound hne ht0 (Rat.le_refl) hρ hz
    have k2 := pow_lt_pow' (Rat.le_of_lt hτ0) (show τ < t by grind) hlen0
    have k3 := pow_anti (Rat.le_of_lt ht0) ht1 (show 1 ≤ l₂.length by omega)
    rw [← hτ] at k1
    rw [Rat.pow_succ] at hR1
    have k5 : t ^ 1 = t := by grind
    rw [k5] at k3
    generalize prod l₂ (fun x => t * (u x / (1 - u x))) = R at *
    generalize τ ^ l₂.length = X at *
    have k3' : t ^ l₂.length ≤ t := k3
    have k1' : R * (1 + t) ≤ X * (R + t) := k1
    have hRt : 0 < R + t := by grind
    generalize t ^ l₂.length = Y at *
    have k4 := Rat.mul_pos (a := Y - X) (b := R + t) (by grind) hRt
    have k6 := Rat.mul_nonneg (a := t - Y) (b := R) (by grind) (by grind)
    grind
  -- its power dominates the product
  have hτR : prod l₂ (fun x => t * (u x / (1 - u x))) ≤ τ ^ (l₂.length + 1) := by
    apply Classical.byContradiction
    intro hn
    have k1 := mean_bound hne ht0 htτ hρ hz
    have k3 := pow_anti (Rat.le_of_lt hτ0) hτ1 (show 1 ≤ l₂.length by omega)
    rw [← hτ] at k1
    rw [Rat.pow_succ] at hn
    have k5 : τ ^ 1 = τ := by grind
    rw [k5] at k3
    generalize prod l₂ (fun x => t * (u x / (1 - u x))) = R at *
    generalize τ ^ l₂.length = X at *
    have k6 := Rat.mul_nonneg (a := τ - X) (b := R) (by grind) (by grind)
    grind
  -- the admissible pair
  have ht'0 : 0 < t / τ := div_pos' ht0 hτ0
  have ht'1 : t / τ ≤ 1 := by rw [div_le_iff' hτ0]; grind
  have hpow : (t / τ) ^ (l₂.length + 1) ≤ prod l₁ fun x => u x / (1 - u x) := by
    have e : (t / τ) ^ (l₂.length + 1) = t ^ (l₂.length + 1) / τ ^ (l₂.length + 1) := by
      rw [Rat.div_def, mul_pow', inv_pow' (by grind), Rat.div_def]
    rw [e, div_le_iff' (pow_pos' hτ0 _), ← hER]
    have := Rat.mul_nonneg (Rat.le_of_lt hE0) (b := τ ^ (l₂.length + 1) -
      prod l₂ (fun x => t * (u x / (1 - u x)))) (by grind)
    grind
  obtain ⟨ηs, hA, hg⟩ := adm_tighten (k := k) (m := m) (t := t / τ)
    (ηs := l₁.map fun x => u x / (1 - u x)) hm (by simpa using h₁) ht'0 ht'1
    (fun η hη' => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hη'; exact hη x hx)
    (by rw [prod_map, ← h₂]; exact hpow)
  refine ⟨t / τ, ηs, hA, ?_⟩
  have hgain : gain (t / τ) (l₁.map fun x => u x / (1 - u x)) =
      t / τ - (1 + t / τ) * sum l₁ u := by
    unfold gain
    rw [sum_map]
    have : sum l₁ (fun x => u x / (1 - u x) / (1 + u x / (1 - u x))) = sum l₁ u :=
      sum_congr fun x hx => by have := hsmall x hx; grind
    rw [this]
  rw [hgain] at hg
  have h5 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hM0) (Rat.le_of_lt hτ0))
    (b := gain (t / τ) ηs - (t / τ - (1 + t / τ) * sum l₁ u)) (by grind)
  have h6 : τ * (t / τ) = t := by grind
  have h7 : u c * t = 1 - u c := by rw [htdef]; grind
  generalize gain (t / τ) ηs = G at *
  generalize sum l₁ u = A at *
  generalize t / τ = q at *
  have h8 : u c * τ * (G - (q - (1 + q) * A)) =
      u c * τ * G - u c * (τ * q) + u c * τ * A + u c * (τ * q) * A := by grind
  have h9 : u c * t * A = (1 - u c) * A := by rw [h7]
  rw [h8, h6, h7] at h5
  grind

end

end RevPolytope
