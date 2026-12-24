import SimplexCurl.Mixture

/-!
# Three sites: the exact weighting test

With three sites one number, `curl A 0 1 2`, holds all of the curl.
-/

namespace SimplexCurl

theorem fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

theorem sum3 (f : Fin 3 → Rat) : sum f = f 0 + f 1 + f 2 := by
  have : sum f = f 0 + (f 1 + (f 2 + 0)) := rfl
  grind

theorem zeroCurl_three_iff (A : Mat 3) : ZeroCurl A ↔ curl A 0 1 2 = 0 := by
  constructor
  · exact fun h => h 0 1 2
  · intro h i j k
    unfold curl at *
    rcases fin3 i with e | e | e <;> rcases fin3 j with f | f | f <;>
      rcases fin3 k with g | g | g <;> subst e <;> subst f <;> subst g <;> grind

/-! ## Which three-site matrices have a weighted potential -/

theorem balance_two (p q r : Rat) (hp : 0 < p) (hq : q < 0) :
    ∃ x y : Rat, 0 < x ∧ 0 < y ∧ p * x + q * y + r = 0 := by
  by_cases hr : 0 ≤ r
  · refine ⟨1, (p + r) / (-q), by decide, ?_, ?_⟩
    · rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr (by grind))
    · have : -q ≠ 0 := by grind
      grind
  · refine ⟨(-q - r) / p, 1, ?_, by decide, ?_⟩
    · rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr hp)
    · have : p ≠ 0 := by grind
      grind

/-- The preference of site `i` for its next neighbour over the other one. -/
def nextPreference (A : Mat 3) : Vec 3 := fun i =>
  if i = 0 then A 0 1 - A 0 2 else if i = 1 then A 1 2 - A 1 0 else A 2 0 - A 2 1

/-- On three sites, some positive row weights give a potential exactly when the three
preferences are all zero or two of them have opposite signs. -/
theorem weightedPotential_three_iff (A : Mat 3) :
    WeightedPotential A ↔
      (∀ i, nextPreference A i = 0) ∨ ∃ p q, 0 < nextPreference A p ∧ nextPreference A q < 0 := by
  have l0 : nextPreference A 0 = A 0 1 - A 0 2 := rfl
  have l1 : nextPreference A 1 = A 1 2 - A 1 0 := rfl
  have l2 : nextPreference A 2 = A 2 0 - A 2 1 := rfl
  have red : ∀ w : Vec 3, ZeroCurl (fun i j => w i * A i j) ↔
      w 0 * nextPreference A 0 + w 1 * nextPreference A 1 + w 2 * nextPreference A 2 = 0 := fun w => by
    rw [zeroCurl_three_iff, weighted_curl, l0, l1, l2]
  unfold WeightedPotential
  simp only [red]
  generalize nextPreference A = c
  constructor
  · rintro ⟨w, hw, h⟩
    apply Classical.byContradiction
    intro hn
    have hn1 : ¬ ∀ i, c i = 0 := fun h => hn (Or.inl h)
    have hn2 : ∀ p q, 0 < c p → ¬ c q < 0 := fun p q hp hq => hn (Or.inr ⟨p, q, hp, hq⟩)
    have w0 := hw 0; have w1 := hw 1; have w2 := hw 2
    by_cases hpos : ∃ p, 0 < c p
    · obtain ⟨p, hp⟩ := hpos
      have nn : ∀ q, 0 ≤ c q := fun q => by have := hn2 p q hp; grind
      have t := fun i => Rat.mul_nonneg (Rat.le_of_lt (hw i)) (nn i)
      have t0 := t 0; have t1 := t 1; have t2 := t 2
      have tp := Rat.mul_pos (hw p) hp
      rcases fin3 p with e | e | e <;> subst e <;> grind
    · have np : ∀ q, 0 ≤ -c q := fun q => by
        have : ¬ 0 < c q := fun h => hpos ⟨q, h⟩
        grind
      apply hn1
      have t := fun i => Rat.mul_nonneg (Rat.le_of_lt (hw i)) (np i)
      have t0 := t 0; have t1 := t 1; have t2 := t 2
      have z0 : w 0 * c 0 = 0 := by grind
      have z1 : w 1 * c 1 = 0 := by grind
      have z2 : w 2 * c 2 = 0 := by grind
      intro i
      rcases fin3 i with e | e | e <;> subst e
      · exact zero_of_mul_zero w0 z0
      · exact zero_of_mul_zero w1 z1
      · exact zero_of_mul_zero w2 z2
  · rintro (h | ⟨p, q, hp, hq⟩)
    · exact ⟨fun _ => 1, fun _ => (by decide : (0 : Rat) < 1), by rw [h 0, h 1, h 2]; grind⟩
    · have mk : ∀ x y z : Rat, 0 < x → 0 < y → 0 < z → x * c 0 + y * c 1 + z * c 2 = 0 →
          ∃ w : Vec 3, (∀ i, 0 < w i) ∧ w 0 * c 0 + w 1 * c 1 + w 2 * c 2 = 0 :=
        fun x y z hx hy hz h =>
          ⟨fun i => if i = 0 then x else if i = 1 then y else z,
            fun i => by rcases fin3 i with e | e | e <;> subst e <;> simpa using by assumption,
            by simpa using h⟩
      rcases fin3 p with e | e | e <;> rcases fin3 q with f | f | f <;> subst e <;> subst f
      · grind
      · obtain ⟨x, y, hx, hy, h⟩ := balance_two _ _ (c 2) hp hq
        exact mk x y 1 hx hy (by decide) (by grind)
      · obtain ⟨x, y, hx, hy, h⟩ := balance_two _ _ (c 1) hp hq
        exact mk x 1 y hx (by decide) hy (by grind)
      · obtain ⟨x, y, hx, hy, h⟩ := balance_two _ _ (c 2) hp hq
        exact mk y x 1 hy hx (by decide) (by grind)
      · grind
      · obtain ⟨x, y, hx, hy, h⟩ := balance_two _ _ (c 0) hp hq
        exact mk 1 x y (by decide) hx hy (by grind)
      · obtain ⟨x, y, hx, hy, h⟩ := balance_two _ _ (c 1) hp hq
        exact mk y 1 x hy (by decide) hx (by grind)
      · obtain ⟨x, y, hx, hy, h⟩ := balance_two _ _ (c 0) hp hq
        exact mk 1 y x (by decide) hy hx (by grind)
      · grind

end SimplexCurl
