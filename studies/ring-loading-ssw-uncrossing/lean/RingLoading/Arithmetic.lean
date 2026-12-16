import Init

namespace RingLoading

/-- (pos - neg) / (2h), with one common scale h > 0 throughout a problem.
    All operations on numerators are independent of the scale. -/
structure Q where
  pos : Nat
  neg : Nat

instance qZero : Zero Q := ⟨⟨0,0⟩⟩
instance qAdd : Add Q := ⟨fun a b => ⟨a.pos + b.pos, a.neg + b.neg⟩⟩
instance qNeg : Neg Q := ⟨fun a => ⟨a.neg, a.pos⟩⟩
instance qSub : Sub Q := ⟨fun a b => a + -b⟩
instance : LE Q := ⟨fun a b => a.pos + b.neg ≤ b.pos + a.neg⟩
instance (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.pos + b.neg ≤ b.pos + a.neg))

def same (a b : Q) := a.pos + b.neg = b.pos + a.neg
infix:50 " ≃ₚ " => same

def twice (a : Q) := a + a
def hi (a b : Q) := if a ≤ b then b else a
def lo (a b : Q) := if a ≤ b then a else b
def mag (a : Q) := hi a (-a)

theorem cancelRight {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

theorem transport {a b c d : Q} (h : c ≤ d) (e : a+d ≃ₚ b+c) : a ≤ b := by
  change a.pos + b.neg ≤ b.pos + a.neg
  apply cancelRight (c := d.pos + c.neg)
  have t := Nat.add_le_add (Nat.le_refl (b.pos + a.neg))
    (show c.pos + d.neg ≤ d.pos + c.neg from h)
  refine Nat.le_trans (Nat.le_of_eq ?_) t
  change a.pos + d.pos + (b.neg + c.neg) = b.pos + c.pos + (a.neg + d.neg) at e
  rw [Nat.add_assoc a.pos, Nat.add_left_comm b.neg, ← Nat.add_assoc a.pos d.pos, Nat.add_assoc b.pos,
      Nat.add_left_comm a.neg, ← Nat.add_assoc b.pos c.pos]
  exact e

theorem posAdd (a b : Q) : (a+b : Q).pos = a.pos + b.pos := rfl
theorem negAdd (a b : Q) : (a+b : Q).neg = a.neg + b.neg := rfl
theorem posSub (a b : Q) : (a-b : Q).pos = a.pos + b.neg := rfl
theorem negSub (a b : Q) : (a-b : Q).neg = a.neg + b.pos := rfl
theorem posNeg (a : Q) : (-a : Q).pos = a.neg := rfl
theorem negNeg (a : Q) : (-a : Q).neg = a.pos := rfl
theorem posZero : (0 : Q).pos = 0 := rfl
theorem negZero : (0 : Q).neg = 0 := rfl

-- Normalize each side separately so the proof uses only equality congruence.
macro "balance" : tactic => `(tactic| (
  change same _ _
  unfold same
  conv => lhs; simp only [twice, posAdd, negAdd, posSub, negSub, posNeg, negNeg, posZero, negZero,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.zero_add, Nat.add_zero]
  conv => rhs; simp only [twice, posAdd, negAdd, posSub, negSub, posNeg, negNeg, posZero, negZero,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.zero_add, Nat.add_zero]
  ))
macro "via " h:term : tactic => `(tactic| (apply transport $h; balance))

theorem refl (a : Q) : a ≤ a := Nat.le_refl _
theorem addLe {a b c d : Q} (h : a ≤ b) (g : c ≤ d) : a+c ≤ b+d := by
  change a.pos + c.pos + (b.neg + d.neg) ≤ b.pos + d.pos + (a.neg + c.neg)
  rw [Nat.add_assoc, Nat.add_left_comm c.pos, ← Nat.add_assoc a.pos b.neg,
      Nat.add_assoc b.pos, Nat.add_left_comm d.pos, ← Nat.add_assoc b.pos a.neg]
  exact Nat.add_le_add h g

theorem trans {a b c : Q} (h : a ≤ b) (g : b ≤ c) : a ≤ c := by via (addLe h g)
theorem negLe {a b : Q} (h : a ≤ b) : -b ≤ -a := by via h

variable {a b c : Q}

theorem same.le (e : a ≃ₚ b) : a ≤ b := Nat.le_of_eq e
theorem same.ge (e : a ≃ₚ b) : b ≤ a := Nat.le_of_eq (Eq.symm e)
theorem antisymm (h : a ≤ b) (g : b ≤ a) : a ≃ₚ b := Nat.le_antisymm h g
theorem same.sym (e : a ≃ₚ b) : b ≃ₚ a := Eq.symm e
theorem same.chain (e : a ≃ₚ b) (f : b ≃ₚ c) : a ≃ₚ c :=
  antisymm (trans e.le f.le) (trans f.ge e.ge)
theorem flip (h : ¬ a ≤ b) : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)

theorem undouble (h : twice a ≤ twice b) : a ≤ b := by
  cases Nat.le_total (a.pos + b.neg) (b.pos + a.neg) with
  | inl g => exact g
  | inr g =>
    have t : a.pos + b.neg + (a.pos + b.neg) ≤ b.pos + a.neg + (b.pos + a.neg) := by
      rw [Nat.add_assoc, Nat.add_left_comm b.neg, ← Nat.add_assoc a.pos a.pos,
          Nat.add_assoc b.pos, Nat.add_left_comm a.neg, ← Nat.add_assoc b.pos b.pos]
      exact h
    exact cancelRight (Nat.le_trans t (Nat.add_le_add (Nat.le_refl _) g))

theorem leftHi (a b : Q) : a ≤ hi a b := by
  unfold hi
  split
  · assumption
  · exact refl _
theorem rightHi (a b : Q) : b ≤ hi a b := by
  unfold hi
  split
  · exact refl _
  · exact flip ‹_›
theorem hiLe (h : a ≤ c) (g : b ≤ c) : hi a b ≤ c := by
  unfold hi
  split <;> assumption
theorem loLeft (a b : Q) : lo a b ≤ a := by
  unfold lo
  split
  · exact refl _
  · exact flip ‹_›
theorem loRight (a b : Q) : lo a b ≤ b := by
  unfold lo
  split
  · assumption
  · exact refl _
theorem leLo (h : c ≤ a) (g : c ≤ b) : c ≤ lo a b := by
  unfold lo
  split <;> assumption

theorem leMag (a : Q) : a ≤ mag a := leftHi _ _
theorem negLeMag (a : Q) : -a ≤ mag a := rightHi _ _
theorem magLe (h : a ≤ b) (g : -a ≤ b) : mag a ≤ b := hiLe h g
theorem magNeg (a : Q) : mag (-a) ≃ₚ mag a :=
  antisymm (magLe (negLeMag a) (leMag a)) (magLe (negLeMag (-a)) (leMag (-a)))
theorem magPos (h : 0 ≤ a) : mag a ≃ₚ a :=
  antisymm (magLe (refl _) (by via (addLe h h))) (leMag _)
theorem triangle (a b : Q) : mag (a+b) ≤ mag a + mag b :=
  magLe (addLe (leMag _) (leMag _)) (by via (addLe (negLeMag a) (negLeMag b)))
