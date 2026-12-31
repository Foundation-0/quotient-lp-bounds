import RingLoading.Greedy

namespace RingLoading

theorem magSame {a b : Q} (h : a ≃ₚ b) : mag a ≃ₚ mag b :=
  antisymm (magLe (trans h.le (leMag _)) (trans (negLe h.ge) (negLeMag _)))
    (magLe (trans h.ge (leMag _)) (trans (negLe h.le) (negLeMag _)))

theorem hiSame {a b c d : Q} (h : a ≃ₚ b) (g : c ≃ₚ d) : hi a c ≃ₚ hi b d :=
  antisymm (hiLe (trans h.le (leftHi _ _)) (trans g.le (rightHi _ _)))
    (hiLe (trans h.ge (leftHi _ _)) (trans g.ge (rightHi _ _)))

theorem sumMagBound {a b c : Q} (pp : a+b ≤ c) (pn : a-b ≤ c)
    (np : -(a-b) ≤ c) (nn : -(a+b) ≤ c) : mag a + mag b ≤ c := by
  unfold mag hi
  split <;> split
  · exact nn
  · via np
  · exact pn
  · exact pp

theorem max_sum_difference (a b : Q) : hi (mag (a+b)) (mag (a-b)) ≃ₚ mag a + mag b := by
  have l := leftHi (mag (a+b)) (mag (a-b))
  have r := rightHi (mag (a+b)) (mag (a-b))
  exact antisymm (hiLe (triangle a b)
    (trans (triangle a (-b)) (addLe (refl _) (magNeg b).le)))
    (sumMagBound (trans (leMag _) l) (trans (leMag _) r)
      (trans (negLeMag _) r) (trans (negLeMag _) l))

theorem firstCut (z : List Q) : mag (cut z 0) ≃ₚ mag (total z) := by
  unfold cut
  rw [prefZero]
  exact (magSame (show twice 0 - total z ≃ₚ -total z by balance)).chain (magNeg _)

theorem lastCut (z : List Q) : mag (cut z z.length) ≃ₚ mag (total z) := by
  unfold cut
  rw [prefEnd]
  apply magSame
  balance

theorem single (a : Q) : discrepancy [a] ≃ₚ mag a :=
  (hiSame (firstCut [a]) (lastCut [a])).chain
    (antisymm (hiLe (refl _) (refl _)) (leftHi _ _))

theorem middleCut (a b : Q) : mag (cut [a,b] 1) ≃ₚ mag (a-b) := by
  apply magSame
  change twice a - (a+b) ≃ₚ a-b
  balance

theorem pairCuts (a b : Q) : discrepancy [a,b] ≃ₚ hi (mag (a+b)) (mag (a-b)) :=
  (hiSame (hiSame (firstCut [a,b]) (middleCut a b)) (lastCut [a,b])).chain
    (antisymm (hiLe (refl _) (leftHi _ _)) (leftHi _ _))

theorem pair (a b : Q) : discrepancy [a,b] ≃ₚ mag a + mag b :=
  (pairCuts a b).chain (max_sum_difference a b)

variable {H : Q}

def cost (d : Demand H) := lo d.u d.v
def best (d : Demand H) := if d.u ≤ d.v then -d.u else d.v

theorem bestChoice (d : Demand H) : Choice d (best d) := by
  unfold best
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem bestCost (d : Demand H) : mag (best d) ≃ₚ cost d := by
  unfold best cost lo
  split
  · exact (magNeg _).chain (magPos d.hu)
  · exact magPos d.hv

theorem costLower {d : Demand H} {x : Q} (h : Choice d x) : cost d ≤ mag x := by
  cases h with
  | inl e => rw [e]; exact trans (loRight _ _) (leMag _)
  | inr e => rw [e]; exact trans (loLeft _ _) (negLeMag (-d.u))

theorem costHalf (d : Demand H) : cost d ≤ H :=
  undouble (trans (addLe (loLeft _ _) (loRight _ _)) d.width)

theorem minimax_one (d : Demand H) :
    (∃ x, Choice d x ∧ discrepancy [x] ≃ₚ cost d) ∧
    (∀ x, Choice d x → cost d ≤ discrepancy [x]) ∧ cost d ≤ H :=
  ⟨⟨best d, bestChoice d, (single _).chain (bestCost d)⟩,
    fun _ h => trans (costLower h) (single _).ge, costHalf d⟩

theorem minimax_two (d e : Demand H) :
    (∃ x y, Choice d x ∧ Choice e y ∧ discrepancy [x,y] ≃ₚ cost d + cost e) ∧
    (∀ x y, Choice d x → Choice e y → cost d + cost e ≤ discrepancy [x,y]) ∧
    cost d + cost e ≤ twice H :=
  ⟨⟨best d, best e, bestChoice d, bestChoice e, (pair _ _).chain
      (antisymm (addLe (bestCost d).le (bestCost e).le) (addLe (bestCost d).ge (bestCost e).ge))⟩,
    fun _ _ h g => trans (addLe (costLower h) (costLower g)) (pair _ _).ge,
    addLe (costHalf d) (costHalf e)⟩

def halves (h : 0 ≤ H) : Demand H := ⟨H,H,h,h,refl _⟩

theorem halfMagnitude (h : 0 ≤ H) {x : Q} (g : Choice (halves h) x) : mag x ≃ₚ H := by
  cases g with
  | inl e => rw [e]; exact magPos h
  | inr e => rw [e]; exact (magNeg H).chain (magPos h)

theorem tight_one (h : 0 ≤ H) {x : Q} (g : Choice (halves h) x) : discrepancy [x] ≃ₚ H :=
  (single _).chain (halfMagnitude h g)

theorem tight_two (h : 0 ≤ H) {x y : Q} (g : Choice (halves h) x) (f : Choice (halves h) y) :
    discrepancy [x,y] ≃ₚ twice H :=
  (pair _ _).chain (antisymm (addLe (halfMagnitude h g).le (halfMagnitude h f).le)
    (addLe (halfMagnitude h g).ge (halfMagnitude h f).ge))
