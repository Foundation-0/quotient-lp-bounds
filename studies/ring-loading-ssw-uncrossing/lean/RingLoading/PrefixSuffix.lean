import RingLoading.Arithmetic

namespace RingLoading

def peak (f : Nat → Q) (n : Nat) : Q :=
  Nat.rec (f 0) (fun k v => hi v (f (k+1))) n

theorem peakBound {f : Nat → Q} {n : Nat} {b : Q}
    (h : ∀ k, k ≤ n → f k ≤ b) : peak f n ≤ b := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    exact hiLe (ih fun k hk => h k (Nat.le.step hk)) (h _ (Nat.le_refl _))

theorem lePeak (f : Nat → Q) {k n : Nat} (h : k ≤ n) : f k ≤ peak f n := by
  induction h with
  | refl =>
    cases k with
    | zero => exact refl _
    | succ k => exact rightHi (peak f k) _
  | step h ih => exact trans ih (leftHi _ _)

def total : List Q → Q
  | [] => 0
  | a :: z => a + total z

def pref : List Q → Nat → Q
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: z, k+1 => a + pref z k

def suff : List Q → Nat → Q
  | [], _ => 0
  | a :: z, 0 => a + total z
  | _ :: z, k+1 => suff z k

def cut (z : List Q) (k : Nat) := twice (pref z k) - total z
def discrepancy (z : List Q) := peak (fun k => mag (cut z k)) z.length

theorem prefZero (z : List Q) : pref z 0 = 0 := by cases z <;> rfl

theorem prefEnd (z : List Q) : pref z z.length = total z := by
  induction z with
  | nil => rfl
  | cons a z ih => exact congrArg (a + ·) ih

theorem splitSum (z : List Q) (k : Nat) : pref z k + suff z k ≃ₚ total z := by
  induction z generalizing k with
  | nil => exact (show (0 : Q) + 0 ≃ₚ 0 from rfl)
  | cons a z ih =>
    cases k with
    | zero =>
      change (0 : Q) + (a + total z) ≃ₚ a + total z
      balance
    | succ k =>
      change a + pref z k + suff z k ≃ₚ a + total z
      exact antisymm (by via (ih k).le) (by via (ih k).ge)

theorem prefix_suffix_eq_two_prefix_sub_total (z : List Q) (k : Nat) :
    pref z k - suff z k ≃ₚ twice (pref z k) - total z :=
  antisymm (by via (splitSum z k).ge) (by via (splitSum z k).le)

theorem cutBound (z : List Q) {k : Nat} (h : k ≤ z.length) :
    mag (cut z k) ≤ discrepancy z := lePeak (fun i => mag (cut z i)) h

theorem twiceMag {x y : Q} (a : twice x ≤ y) (b : twice (-x) ≤ y) :
    twice (mag x) ≤ y := by
  unfold mag hi
  split <;> assumption

theorem differenceBound {x y s a b : Q} (h : twice x - s ≤ a)
    (g : -(twice y - s) ≤ b) : twice (x-y) ≤ a+b := by via (addLe h g)

theorem cutDistance (z : List Q) (i j : Nat) :
    twice (mag (pref z i - pref z j)) ≤ mag (cut z i) + mag (cut z j) := by
  apply twiceMag
  · exact differenceBound (leMag _) (negLeMag _)
  · have t := differenceBound (x := pref z j) (y := pref z i) (s := total z)
      (leMag _) (negLeMag _)
    unfold cut
    via t

theorem prefixDistance (z : List Q) {i j : Nat} (a : i ≤ z.length) (b : j ≤ z.length) :
    mag (pref z i - pref z j) ≤ discrepancy z :=
  undouble (trans (cutDistance z i j) (addLe (cutBound z a) (cutBound z b)))

def pmax (z : List Q) := peak (pref z) z.length
def pmin (z : List Q) := -peak (fun k => -pref z k) z.length

theorem range_lower_bound (z : List Q) : pmax z - pmin z ≤ discrepancy z := by
  have t : pmax z ≤ discrepancy z + pmin z := by
    apply peakBound
    intro i a
    have u : peak (fun k => -pref z k) z.length ≤ discrepancy z - pref z i := by
      apply peakBound
      intro j b
      via (trans (leMag _) (prefixDistance z a b))
    unfold pmin
    via u
  via t

def negate : List Q → List Q
  | [] => []
  | a :: z => -a :: negate z

theorem negLength (z : List Q) : (negate z).length = z.length := by
  induction z with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem negTotal (z : List Q) : total (negate z) = -total z := by
  induction z with
  | nil => rfl
  | cons a _ ih => exact congrArg (-a + ·) ih

theorem negPref (z : List Q) (k : Nat) : pref (negate z) k = -pref z k := by
  induction z generalizing k with
  | nil => rfl
  | cons a _ ih =>
    cases k with
    | zero => rfl
    | succ k => exact congrArg (-a + ·) (ih k)

theorem negCut (z : List Q) (k : Nat) : cut (negate z) k = -cut z k := by
  unfold cut
  rw [negTotal, negPref]
  rfl

theorem discrepancy_negate (z : List Q) : discrepancy (negate z) ≃ₚ discrepancy z := by
  unfold discrepancy
  rw [negLength]
  apply antisymm
  · apply peakBound
    intro k h
    rw [negCut]
    exact trans (magNeg _).le (cutBound z h)
  · apply peakBound
    intro k h
    have t := lePeak (fun i => mag (cut (negate z) i)) h
    change mag (cut (negate z) k) ≤ _ at t
    rw [negCut] at t
    exact trans (magNeg _).ge t
