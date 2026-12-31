import Init
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Ternary

def k (n x : Nat) : Int := 2 * (n : Int) - 3 * (x : Int)
def h (n x : Nat) : Int := k n x * (k n x - 1) - 2 * (n : Int)
def t (n x : Nat) : Int :=
  (k n x - 2) * h n x - 4 * ((n : Int) - 1) * k n x

def hit (d x : Nat) : Int := if x % 3 = d % 3 then 1 else 0
def nz (x : Nat) : Int := if x % 3 = 0 then 0 else 1
def score (n : Nat) (a b c e : Int) (x : Nat) : Int :=
  a + b * k n x + c * h n x + e * t n x

def valid (n d : Nat) (a b c e p q : Int) : Bool :=
  (List.range (n + 1 - d)).all fun i =>
    decide (score n a b c e (i+d) ≤ p * hit d (i+d) + q * nz (i+d))

def total (f : Nat → Int) : List Nat → Int
  | [] => 0
  | x :: xs => f x + total f xs

structure Spectrum (n d M B D : Nat) (xs : List Nat) : Prop where
  size : xs.length + 1 = M
  wt : ∀ x ∈ xs, d ≤ x ∧ x ≤ n
  m1 : 0 ≤ k n 0 + total (k n) xs
  m2 : 0 ≤ h n 0 + total (h n) xs
  m3 : 0 ≤ t n 0 + total (t n) xs
  same : total (hit d) xs ≤ (B : Int)
  other : total nz xs ≤ (D : Int)

theorem bound (n d : Nat) (a b c e p q : Int)
    (v : valid n d a b c e p q = true)
    (xs : List Nat) (w : ∀ x ∈ xs, d ≤ x ∧ x ≤ n) :
    a * (xs.length : Int) + b * total (k n) xs + c * total (h n) xs +
    e * total (t n) xs ≤ p * total (hit d) xs + q * total nz xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have ⟨lo, hi⟩ := w x (by simp)
    have j := List.all_eq_true.mp v (x-d) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel lo] at j
    have u : score n a b c e x ≤ p * hit d x + q * nz x :=
      of_decide_eq_true j
    unfold score at u
    have r := ih (fun y hy => w y (by simp [hy]))
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one, total,
      Int.mul_add, Int.mul_one]
    omega

def cert (n d M B D : Nat) (a b c e p q : Int) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧ 0 ≤ p ∧ 0 ≤ q ∧
  valid n d a b c e p q = true ∧
  score n a b c e 0 + p * (B : Int) + q * (D : Int) < a * (M : Int)

theorem exclude {n d M B D : Nat} (a b c e p q : Int)
    (v : cert n d M B D a b c e p q)
    {xs : List Nat} (s : Spectrum n d M B D xs) : False := by
  obtain ⟨_,hb,hc,he,hp,hq,f,neg⟩ := v
  have u := bound n d a b c e p q f xs s.wt
  rw [← s.size, Int.natCast_add, Int.natCast_one, Int.mul_add a,
    Int.mul_one] at neg
  have j := Int.mul_le_mul_of_nonneg_left s.m1 hb
  have l := Int.mul_le_mul_of_nonneg_left s.m2 hc
  have r := Int.mul_le_mul_of_nonneg_left s.m3 he
  have y := Int.mul_le_mul_of_nonneg_left s.same hp
  have z := Int.mul_le_mul_of_nonneg_left s.other hq
  simp only [Int.mul_zero, Int.mul_add] at j l r
  unfold score at neg
  omega

def digits : List Nat := [0,1,2]
def block (r s w : Nat) : List Nat :=
  digits.flatMap fun i => digits.flatMap fun j => digits.map fun l =>
    w + r * (i*i + j*j) + s * l*l

def localOK : Bool :=
  ([1,2] : List Nat).all fun r => digits.all fun w =>
    decide (total (hit r) (digits.map fun i => w + r*i*i) ≤ 2) &&
    digits.all fun u =>
      let s := (r + 18 - 2*r*u*u) % 3
      decide (s ≠ 0 ∧ total (hit r) (block r s w) ≤ 12 ∧
        total nz (block r s w) ≤ 21)

theorem residues : localOK = true := by decide +kernel

theorem n193k8 {xs : List Nat}
    (s : Spectrum 193 125 6561 4374 6561 xs) : False :=
  exclude 13956 1746 60 1 5670 0 (by unfold cert; decide +kernel) s

theorem n233k8 {xs : List Nat}
    (s : Spectrum 233 152 6561 4374 6561 xs) : False :=
  exclude 25134 2910 87 1 9234 0 (by unfold cert; decide +kernel) s

theorem n242k8 {xs : List Nat}
    (s : Spectrum 242 158 6561 4374 6561 xs) : False :=
  exclude 27594 3210 93 1 10260 0 (by unfold cert; decide +kernel) s

theorem n242k9 {xs : List Nat}
    (s : Spectrum 242 156 19683 19683 19683 xs) : False :=
  exclude 7416 1446 48 1 0 0 (by unfold cert; decide +kernel) s

theorem n192k8 {xs : List Nat}
    (s : Spectrum 192 124 6561 2916 5103 xs) : False :=
  exclude 94920 12516 444 7 45792 5616 (by unfold cert; decide +kernel) s

theorem n232k8 {xs : List Nat}
    (s : Spectrum 232 151 6561 2916 5103 xs) : False :=
  exclude 29640 2988 87 1 10152 8208 (by unfold cert; decide +kernel) s

theorem n241k8 {xs : List Nat}
    (s : Spectrum 241 157 6561 2916 5103 xs) : False :=
  exclude 31170 3042 87 1 10152 8208 (by unfold cert; decide +kernel) s

theorem n241k9 {xs : List Nat}
    (s : Spectrum 241 155 19683 8748 15309 xs) : False :=
  exclude 9480 1440 42 1 5670 0 (by unfold cert; decide +kernel) s

end Ternary
