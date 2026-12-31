import RingLoading.PrefixSuffix

namespace RingLoading

/-- H is the numerator of one half. The unit demand has numerator H + H. -/
structure Demand (H : Q) where
  u : Q
  v : Q
  hu : 0 ≤ u
  hv : 0 ≤ v
  width : u + v ≤ twice H

variable {H : Q}

def Choice (d : Demand H) (x : Q) := x = d.v ∨ x = -d.u

def step (p : Q) (d : Demand H) := if p + d.v ≤ H then d.v else -d.u

theorem stepChoice (p : Q) (d : Demand H) : Choice d (step p d) := by
  unfold step
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem fallback (p : Q) (d : Demand H) (h : ¬ p + d.v ≤ H) : -(p + -d.u) ≤ H := by
  via (addLe (flip h) d.width)

theorem stepBound (p : Q) (d : Demand H) (hp : mag p ≤ H) : mag (p + step p d) ≤ H := by
  unfold step
  split
  · exact magLe ‹_› (by via (addLe (trans (negLeMag p) hp) d.hv))
  · exact magLe (by via (addLe (trans (leMag p) hp) d.hu)) (fallback p d ‹_›)

def greedy (p : Q) : List (Demand H) → List Q
  | [] => []
  | d :: ds => step p d :: greedy (p + step p d) ds

inductive Signing : List (Demand H) → List Q → Prop
  | nil : Signing [] []
  | cons {d x ds z} : Choice d x → Signing ds z → Signing (d :: ds) (x :: z)

theorem greedySigning (p : Q) (ds : List (Demand H)) : Signing ds (greedy p ds) := by
  induction ds generalizing p with
  | nil => exact .nil
  | cons d _ ih => exact .cons (stepChoice p d) (ih _)

theorem greedyLength (p : Q) (ds : List (Demand H)) : (greedy p ds).length = ds.length := by
  induction ds generalizing p with
  | nil => rfl
  | cons d _ ih => exact congrArg Nat.succ (ih (p + step p d))

theorem mkEq {a b c d : Nat} (h : a = b) (g : c = d) : Q.mk a c = Q.mk b d := by rw [h, g]

theorem addZero (p : Q) : p + 0 = p := rfl
theorem zeroAdd (p : Q) : 0 + p = p := by
  cases p with
  | mk a b => exact mkEq (Nat.zero_add a) (Nat.zero_add b)

theorem assoc (p a b : Q) : p + (a+b) = p+a+b :=
  mkEq (Nat.add_assoc p.pos a.pos b.pos).symm (Nat.add_assoc p.neg a.neg b.neg).symm

theorem greedyInvariant (p : Q) (ds : List (Demand H)) (hp : mag p ≤ H) (k : Nat) :
    mag (p + pref (greedy p ds) k) ≤ H := by
  induction ds generalizing p k with
  | nil => exact hp
  | cons d ds ih =>
    cases k with
    | zero => exact hp
    | succ k =>
      change mag (p + (step p d + pref (greedy (p + step p d) ds) k)) ≤ H
      rw [assoc]
      exact ih _ (stepBound p d hp) k

theorem greedyPrefixes (h : 0 ≤ H) (ds : List (Demand H)) (k : Nat) :
    mag (pref (greedy 0 ds) k) ≤ H := by
  have t := greedyInvariant 0 ds (magLe h h) k
  rw [zeroAdd] at t
  exact t

theorem greedyTotal (h : 0 ≤ H) (ds : List (Demand H)) : mag (total (greedy 0 ds)) ≤ H := by
  rw [← prefEnd]
  exact greedyPrefixes h ds _

theorem bandCut {p s : Q} (a : mag p ≤ H) (b : mag s ≤ H) :
    mag (twice p - s) ≤ twice H + H :=
  magLe (addLe (addLe (trans (leMag p) a) (trans (leMag p) a)) (trans (negLeMag s) b))
    (addLe (addLe (trans (negLeMag p) a) (trans (negLeMag p) a)) (trans (leMag s) b))

theorem greedy_discrepancy_le_three_halves (h : 0 ≤ H) (ds : List (Demand H)) :
    discrepancy (greedy 0 ds) ≤ twice H + H :=
  peakBound fun k _ => bandCut (greedyPrefixes h ds k) (greedyTotal h ds)
