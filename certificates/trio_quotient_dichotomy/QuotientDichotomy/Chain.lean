/-
The uniform directed chain: `m` rows and `m` columns of equal weight `1/m`, observed cells
`(i, i)` and `(i+1, i)`. The best constant in `η ≥ c ‖X - M‖²` on the unit ball is of order
`m⁻²`, with both directions proved here for every `m ≥ 2`:
* `chain_lower`: `‖X - M‖² ≤ 324 m² η` for every competitor in the unit ball,
* `chain_family`: competitors with `m² η ≤ 8192 ‖X - M‖²`, arbitrarily close to the target.
-/
import QuotientDichotomy.Dichotomy

namespace QuotientDichotomy
open Lean.Grind

/-- Observed cells of the directed chain. -/
def chainE (m : Nat) (i j : Fin m) : Prop := i.val = j.val ∨ i.val = j.val + 1

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

/-- Equal weights `1/m`. -/
def unif (K : Type) [Field K] (m : Nat) : Fin m → K := fun _ => (m : K)⁻¹

/-- The chain carries the diagonal table, so the general classification applies to it. -/
theorem chain_transport {m : Nat} (hm : 0 < m) :
    Transport (chainE m) (fun i j => if i = j then (m : K)⁻¹ else 0) (unif K m) (unif K m) := by
  have hp : (0 : K) < (m : K)⁻¹ := inv_pos' (cast_pos hm)
  refine ⟨?_, ?_, ?_, ?_, fun _ => hp, fun _ => hp, ?_⟩
  · intro i j; split <;> grind
  · intro i j h; split at h
    · rename_i e; exact .inl (by rw [e])
    · grind
  · intro i
    rw [fsum_congr fun j => show (if i = j then (m : K)⁻¹ else 0) = if j = i then unif K m j else 0
      by simp only [eq_comm, unif]]
    exact fsum_pick _ i
  · intro j; exact fsum_pick (unif K m) j
  · unfold unif
    rw [fsum_const]
    have := cast_pos (K := K) hm
    exact Field.mul_inv_cancel (by grind)

/-! ### Every competitor: `‖X - M‖² ≤ 324 m² η` -/

/-- Absolute value. -/
noncomputable def ab (x : K) : K := open Classical in if 0 ≤ x then x else -x

theorem ab_facts (x : K) : 0 ≤ ab x ∧ x ≤ ab x ∧ -(ab x) ≤ x ∧ ab x * ab x = x * x := by
  unfold ab; split <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Partial sums over naturals. -/
def psum (h : Nat → K) (n : Nat) : K := fsum fun i : Fin n => h i.val

theorem psum_succ (h : Nat → K) (n : Nat) : psum h (n + 1) = psum h n + h n := rfl

theorem psum_mono {h : Nat → K} {m : Nat} (hh : ∀ k, k < m → 0 ≤ h k) {i j : Nat} (hij : i ≤ j)
    (hj : j ≤ m) : psum h i ≤ psum h j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; grind
  | succ j ih =>
    by_cases he : i = j + 1
    · subst he; grind
    · have h1 := ih (by omega) (by omega)
      have h2 := hh j (by omega)
      rw [psum_succ]; grind

/-- Data of a chain competitor: `x` rows, `y` columns, unit dot products on the chain. -/
structure ChainFit {d : Nat} (m : Nat) (x y : Nat → Fin d → K) : Prop where
  diag : ∀ k, k < m → dot (x k) (y k) = 1
  sub : ∀ k, k + 1 < m → dot (x (k + 1)) (y k) = 1

variable {d m : Nat} {x y : Nat → Fin d → K}

/-- Excess of row `k` and column `k` together. -/
def exc (x y : Nat → Fin d → K) (k : Nat) : K := nsq (x k) + nsq (y k) - 2

theorem ChainFit.exc_eq (h : ChainFit m x y) {k : Nat} (hk : k < m) :
    dist2 (x k) (y k) = exc x y k := by
  rw [dist2_eq, h.diag k hk]; unfold exc; grind

theorem ChainFit.exc_nn (h : ChainFit m x y) {k : Nat} (hk : k < m) : 0 ≤ exc x y k := by
  rw [← h.exc_eq hk]; exact dist2_nn _ _

theorem budget_nn {n : Nat} {W : K} {u v : Fin d → K} (h : dist2 u v ≤ ((n + 1 : Nat) : K) * W) :
    0 ≤ W := by
  have hp : (0 : K) < ((n + 1 : Nat) : K) := cast_pos (by omega)
  apply le_of_mul_le hp
  have := dist2_nn u v
  grind

/-- Walking up the chain from column `i` to row `i + 1 + e`. The budget telescopes: the squared
cross steps cost only the two end excesses plus the diagonal excesses in between. -/
theorem ChainFit.walk (h : ChainFit m x y) (i e : Nat) (he : i + 1 + e < m) :
    dist2 (y i) (x (i + 1 + e)) ≤ ((2 * e + 1 : Nat) : K) *
      (nsq (x (i + 1 + e)) - 1 + (nsq (y i) - 1) +
        2 * (psum (exc x y) (i + 1 + e) - psum (exc x y) (i + 1))) := by
  induction e with
  | zero =>
    rw [dist2_comm, dist2_eq, Nat.add_zero, h.sub i (by omega)]
    rw [show 2 * 0 + 1 = 0 + 1 from rfl, cast_succ, cast_zero]
    grind
  | succ e ih =>
    have h0 := ih (by omega)
    have h1 := h.exc_eq (k := i + 1 + e) (by omega)
    have h2 : dist2 (y (i + 1 + e)) (x (i + 1 + e + 1))
        = nsq (x (i + 1 + e + 1)) + nsq (y (i + 1 + e)) - 2 := by
      rw [dist2_comm, dist2_eq, h.sub (i + 1 + e) (by omega)]; grind
    have hW := budget_nn h0
    have g1 := dist2_extend hW h0 (Std.le_of_eq h1) (by omega)
    have g2 := dist2_extend (budget_nn g1) g1 (Std.le_of_eq h2) (by omega)
    rw [show i + 1 + (e + 1) = i + 1 + e + 1 by omega, psum_succ,
      show 2 * (e + 1) + 1 = 2 * e + 1 + 1 + 1 by omega]
    unfold exc at g2 ⊢
    grind

/-- Size of the two excesses at index `k`. -/
noncomputable def dev (x y : Nat → Fin d → K) (k : Nat) : K := ab (nsq (x k) - 1) + ab (nsq (y k) - 1)

theorem dev_nn (k : Nat) : 0 ≤ dev x y k := by
  have h1 := ab_facts (nsq (x k) - 1); have h2 := ab_facts (nsq (y k) - 1)
  unfold dev; grind

/-- All row-column distances: at most `2m` steps against a budget of end excesses plus `2H`. -/
theorem ChainFit.dist_le (h : ChainFit m x y) {i j : Nat} (hi : i < m) (hj : j < m) :
    dist2 (x i) (y j) ≤ 2 * (m : K) * (dev x y i + dev x y j + 2 * psum (exc x y) m) := by
  have hexc : ∀ k, k < m → 0 ≤ exc x y k := fun k hk => h.exc_nn hk
  have hS := fun (i j : Nat) (hij : i ≤ j) (hj : j ≤ m) => psum_mono hexc hij hj
  have hH : 0 ≤ psum (exc x y) m := hS 0 m (by omega) (by omega)
  have fi1 := ab_facts (nsq (x i) - 1); have fi2 := ab_facts (nsq (y i) - 1)
  have fj1 := ab_facts (nsq (x j) - 1); have fj2 := ab_facts (nsq (y j) - 1)
  have hbud : 0 ≤ dev x y i + dev x y j + 2 * psum (exc x y) m := by
    have := dev_nn (x := x) (y := y) i; have := dev_nn (x := x) (y := y) j; grind
  have fin : ∀ (n : Nat) (W : K), n ≤ 2 * m → 0 ≤ W →
      W ≤ dev x y i + dev x y j + 2 * psum (exc x y) m → dist2 (x i) (y j) ≤ n * W →
      dist2 (x i) (y j) ≤ 2 * (m : K) * (dev x y i + dev x y j + 2 * psum (exc x y) m) := by
    intro n W hn hW hle hd
    have h1 := mul_le_mul_l (cast_nn (K := K) n) hle
    have h2 := mul_le_mul_l hbud (cast_le (K := K) hn)
    have h3 : ((2 * m : Nat) : K) = 2 * (m : K) := by
      rw [show 2 * m = m + m by omega, cast_add]; grind
    rw [h3] at h2
    grind
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · -- row below column
    obtain ⟨e, rfl⟩ : ∃ e, j = i + 1 + e := ⟨j - (i + 1), by omega⟩
    have g0 := h.walk i e hj
    have g1 := dist2_extend (budget_nn g0) g0 (Std.le_of_eq (h.exc_eq hj)) (by omega)
    have hi' : dist2 (y i) (x i) ≤ exc x y i := by
      rw [dist2_comm]; exact Std.le_of_eq (h.exc_eq hi)
    have g2 := dist2_extend (z := x i) (budget_nn (by rw [dist2_comm]; exact g1))
      (by rw [dist2_comm]; exact g1)
      hi' (by omega)
    rw [dist2_comm] at g2
    refine fin _ _ (by omega) (budget_nn (by exact g2)) ?_ g2
    have k1 := hS 0 i (by omega) (by omega)
    have k2 := hS (i + 1 + e + 1) m (by omega) (by omega)
    have k0 : psum (exc x y) 0 = 0 := rfl
    rw [psum_succ] at k2
    have k3 := psum_succ (exc x y) i
    have k4 := hexc i hi
    have k5 := hexc _ hj
    unfold dev
    grind
  · subst hij
    refine fin 1 _ (by omega) (h.exc_nn hi) ?_ ?_
    · have e : exc x y i = nsq (x i) + nsq (y i) - 2 := rfl
      unfold dev; grind
    · rw [h.exc_eq hi, show (1 : Nat) = 0 + 1 from rfl, cast_succ, cast_zero]; grind
  · obtain ⟨e, rfl⟩ : ∃ e, i = j + 1 + e := ⟨i - (j + 1), by omega⟩
    have g0 := h.walk j e hi
    have hW := budget_nn g0
    rw [dist2_comm] at g0
    refine fin _ _ (by omega) hW ?_ g0
    have k1 := hS 0 (j + 1) (by omega) (by omega)
    have k2 := hS (j + 1 + e) m (by omega) (by omega)
    have k0 : psum (exc x y) 0 = 0 := rfl
    unfold dev
    grind

/-- **Lower half.** Every chain competitor in the unit ball satisfies
`‖X - M‖² ≤ 324 m² η`. -/
theorem chain_lower {m : Nat} (hm : 0 < m) {P Q : Fin m → Fin d → K}
    (hf : Fits (chainE m) P Q) (h1 : err (unif K m) (unif K m) P Q ≤ 1) :
    err (unif K m) (unif K m) P Q
      ≤ 324 * ((m : K) * m) * gap (unif K m) (unif K m) P Q := by
  let x : Nat → Fin d → K := fun k => if h : k < m then P ⟨k, h⟩ else fun _ => 0
  let y : Nat → Fin d → K := fun k => if h : k < m then Q ⟨k, h⟩ else fun _ => 0
  have hx : ∀ i : Fin m, x i.val = P i := fun i => by simp [x]
  have hy : ∀ i : Fin m, y i.val = Q i := fun i => by simp [y]
  have hc : ChainFit m x y := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [hx ⟨k, hk⟩, hy ⟨k, hk⟩]; exact hf _ _ (.inl rfl)
    · rw [hx ⟨k + 1, hk⟩, hy ⟨k, by omega⟩]; exact hf _ _ (.inr rfl)
  have hmp : (0 : K) < m := cast_pos hm
  have hm1 : (1 : K) ≤ m := by
    have := cast_le (K := K) (show 1 ≤ m from hm)
    rwa [show (1 : Nat) = 0 + 1 from rfl, cast_succ, cast_zero,
      show (0 : K) + 1 = 1 by grind] at this
  have hw : (m : K) * (m : K)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hwp := inv_pos' hmp
  -- the total excess is `2 m η`
  have hH : psum (exc x y) m = 2 * m * gap (unif K m) (unif K m) P Q := by
    have e1 : psum (exc x y) m = fsum (fun i => nsq (P i)) + fsum (fun j => nsq (Q j)) - m * 2 := by
      unfold psum
      rw [← fsum_const, ← fsum_add, ← fsum_sub]
      exact fsum_congr fun i => by unfold exc; rw [hx, hy]
    unfold gap unif
    rw [fsum_mul, fsum_mul, e1]
    generalize fsum (fun i => nsq (P i)) = s
    generalize fsum (fun i => nsq (Q i)) = t
    grind
  have hg : 0 ≤ gap (unif K m) (unif K m) P Q := gap_nn (chain_transport hm) hf
  generalize gap (unif K m) (unif K m) P Q = η at hH hg ⊢
  by_cases hη : (m : K) * m * η ≤ 1
  · -- small excess: sum the squared entry errors
    have hexc : ∀ i : Fin m, 0 ≤ exc x y i.val := fun i => hc.exc_nn i.isLt
    generalize hHe : psum (exc x y) m = H at hH
    have hH0 : 0 ≤ H := by rw [← hHe]; exact fsum_nn hexc
    have hdev : ∀ i : Fin m, dev x y i.val * dev x y i.val
        ≤ 2 * (exc x y i.val * exc x y i.val + 2 * exc x y i.val) := by
      intro i
      have h2 := one_le_nsq_mul (hc.diag i.val i.isLt)
      have h3 := pinch (s := nsq (x i.val) - 1) (t := nsq (y i.val) - 1) (z := exc x y i.val)
        (by grind) (by have := hexc i; unfold exc at this; grind) (by unfold exc; grind)
      have f1 := ab_facts (nsq (x i.val) - 1); have f2 := ab_facts (nsq (y i.val) - 1)
      have := sq_nn (ab (nsq (x i.val) - 1) - ab (nsq (y i.val) - 1))
      unfold dev; grind
    have hcell : ∀ i j : Fin m, (dot (P i) (Q j) - 1) * (dot (P i) (Q j) - 1) ≤
        (1 + 2 * (m : K)) * (1 + 2 * (m : K)) / 4 *
        (6 * (exc x y i.val * exc x y i.val + 2 * exc x y i.val) +
          6 * (exc x y j.val * exc x y j.val + 2 * exc x y j.val) + 12 * (H * H)) := by
      intro i j
      have h2 := hc.dist_le i.isLt j.isLt
      rw [hx, hy, hHe] at h2
      have h3 := dist2_eq (P i) (Q j)
      have h4 := dist2_nn (P i) (Q j)
      have a1 := ab_facts (nsq (P i) - 1); have a2 := ab_facts (nsq (Q j) - 1)
      have b1 : nsq (P i) - 1 ≤ dev x y i.val ∧ -(dev x y i.val) ≤ nsq (P i) - 1 := by
        have := ab_facts (nsq (y i.val) - 1)
        unfold dev; rw [hx]; grind
      have b2 : nsq (Q j) - 1 ≤ dev x y j.val ∧ -(dev x y j.val) ≤ nsq (Q j) - 1 := by
        have := ab_facts (nsq (x j.val) - 1)
        unfold dev; rw [hy]; grind
      have c1 := dev_nn (x := x) (y := y) i.val; have c2 := dev_nn (x := x) (y := y) j.val
      have d1 := hdev i; have d2 := hdev j
      generalize dev x y i.val = u at *
      generalize dev x y j.val = v at *
      have h5 : 0 ≤ 2 * (m : K) * (u + v + 2 * H) := mul_nn (by grind) (by grind)
      have h6 := sq_le_of_abs (x := dot (P i) (Q j) - 1)
        (y := (1 + 2 * (m : K)) / 2 * (u + v + 2 * H)) (by grind) (by grind)
      have h7 : (u + v + 2 * H) * (u + v + 2 * H) ≤ 3 * (u * u + v * v + 4 * (H * H)) := by
        have := sq_nn (u - v); have := sq_nn (u - 2 * H); have := sq_nn (v - 2 * H); grind
      have h8 := mul_le_mul_l (show 0 ≤ (1 + 2 * (m : K)) * (1 + 2 * (m : K)) / 4 by
        have := sq_nn (1 + 2 * (m : K)); grind) (Std.le_trans h7 (show _ ≤
          6 * (exc x y i.val * exc x y i.val + 2 * exc x y i.val) +
          6 * (exc x y j.val * exc x y j.val + 2 * exc x y j.val) + 12 * (H * H) by grind))
      grind
    have hsq : fsum (fun i : Fin m => exc x y i.val * exc x y i.val) ≤ H * H := by
      have h2 : fsum (fun i : Fin m => exc x y i.val * exc x y i.val)
          ≤ fsum (fun i : Fin m => H * exc x y i.val) := fsum_mono fun i => by
        have h3 : exc x y i.val ≤ H := by
          rw [← hHe]; exact le_fsum (f := fun i : Fin m => exc x y i.val) hexc i
        have := mul_le_mul_l (hexc i) h3; grind
      rw [fsum_mul] at h2
      have : fsum (fun i : Fin m => exc x y i.val) = H := hHe
      rw [this] at h2; exact h2
    have hcol : ∀ c : K, fsum (fun i : Fin m => (m : K)⁻¹ * c) = c := by
      intro c; rw [fsum_const]; grind
    let G : Fin m → K := fun i => exc x y i.val * exc x y i.val + 2 * exc x y i.val
    have hG : fsum G ≤ H * H + 2 * H := by
      have : fsum G = fsum (fun i : Fin m => exc x y i.val * exc x y i.val) + 2 * H := by
        rw [← hHe]; unfold psum; rw [← fsum_mul, ← fsum_add]
      rw [this]; grind
    have hA : 0 ≤ (1 + 2 * (m : K)) * (1 + 2 * (m : K)) / 4 := by
      have := sq_nn (1 + 2 * (m : K)); grind
    generalize hAe : (1 + 2 * (m : K)) * (1 + 2 * (m : K)) / 4 = A at hA hcell
    have htot : err (unif K m) (unif K m) P Q ≤
        A * (12 * (m : K)⁻¹ * fsum G + 12 * (H * H)) := by
      have h2 : err (unif K m) (unif K m) P Q ≤ fsum fun i : Fin m => fsum fun j : Fin m =>
          (m : K)⁻¹ * ((m : K)⁻¹ * (A * (6 * G i + 12 * (H * H))))
            + (m : K)⁻¹ * (m : K)⁻¹ * A * 6 * G j := by
        refine fsum_mono fun i => fsum_mono fun j => ?_
        have h3 := mul_le_mul_l (mul_nn (Std.le_of_lt hwp) (Std.le_of_lt hwp)) (hcell i j)
        simp only [unif, G]
        grind
      have h4 : (fsum fun i : Fin m => fsum fun j : Fin m =>
          (m : K)⁻¹ * ((m : K)⁻¹ * (A * (6 * G i + 12 * (H * H))))
            + (m : K)⁻¹ * (m : K)⁻¹ * A * 6 * G j)
          = A * (12 * (m : K)⁻¹ * fsum G + 12 * (H * H)) := by
        rw [fsum_congr fun i => show _ = (m : K)⁻¹ * (A * 12 * (H * H)
            + (m : K)⁻¹ * A * 6 * fsum G) + (m : K)⁻¹ * A * 6 * G i by
          rw [fsum_add, hcol, fsum_mul]; grind]
        rw [fsum_add, hcol, fsum_mul]; grind
      grind
    have hwη : 0 ≤ (m : K)⁻¹ := Std.le_of_lt hwp
    have h2 := mul_le_mul_l hwη hG
    have h3 : 12 * (m : K)⁻¹ * fsum G + 12 * (H * H) ≤ 144 * η := by
      have e1 : (m : K)⁻¹ * (H * H + 2 * H) = 4 * (m * η * η) + 4 * η := by rw [hH]; grind
      have e2 : H * H = 4 * (m * m * η * η) := by rw [hH]; grind
      have h4 := mul_le_mul_l hg hη
      have h5 : (m : K) * η * η ≤ m * m * η * η := by
        have := mul_le_mul_l (mul_nn (mul_nn (Std.le_of_lt hmp) hg) hg) hm1
        grind
      grind
    have h4 := mul_le_mul_l hA h3
    have h5 : A ≤ 9 / 4 * (m * m) := by
      rw [← hAe]
      have := mul_nn (show 0 ≤ (m : K) - 1 by grind) (show 0 ≤ (m : K) - 1 by grind)
      have := mul_nn (show 0 ≤ (m : K) - 1 by grind) (Std.le_of_lt hmp)
      grind
    have h6 := mul_le_mul_l (show 0 ≤ 144 * η by grind) h5
    grind
  · -- large excess: the unit ball already gives the claim
    grind

/-! ### Explicit competitors: `m² η ≤ 8192 ‖X - M‖²` -/

/-- Real and imaginary part of `(1 + iT)^k`. -/
def cpow (T : K) : Nat → K × K
  | 0 => (1, 0)
  | k + 1 => ((cpow T k).1 - T * (cpow T k).2, (cpow T k).2 + T * (cpow T k).1)

/-- Real part of `(1 + iT)^i` times the conjugate of `(1 + iT)^j`. -/
def cdot (T : K) (i j : Nat) : K :=
  (cpow T i).1 * (cpow T j).1 + (cpow T i).2 * (cpow T j).2

theorem cdot_shift (T : K) (j k : Nat) : cdot T (j + k) j = (1 + T * T) ^ j * (cpow T k).1 := by
  induction j with
  | zero => rw [pow_zero']; unfold cdot; simp only [cpow, Nat.zero_add]; grind
  | succ j ih =>
    have e : cdot T (j + 1 + k) (j + 1) = (1 + T * T) * cdot T (j + k) j := by
      rw [show j + 1 + k = j + k + 1 by omega]
      unfold cdot; simp only [cpow]; grind
    rw [e, ih, pow_succ']; grind

theorem cdot_comm (T : K) (i j : Nat) : cdot T i j = cdot T j i := by unfold cdot; grind

/-- Size of the powers while the total turning `k T` is at most 1. -/
theorem cpow_bounds {T : K} (hT : 0 ≤ T) {k : Nat} (hk : (k : K) * T ≤ 1) :
    (cpow T k).2 ≤ k * T ∧ k * T ≤ 2 * (cpow T k).2 ∧
    (k * k - k) * (T * T) ≤ 4 * (1 - (cpow T k).1) ∧
    2 * (1 - (cpow T k).1) ≤ (k * k - k) * (T * T) := by
  induction k with
  | zero => simp only [cpow]; rw [cast_zero]; grind
  | succ k ih =>
    rw [cast_succ] at hk ⊢
    have hk0 := cast_nn (K := K) k
    have h0 := mul_nn hk0 hT
    obtain ⟨h1, h2, h3, h4⟩ := ih (by grind)
    have hTT := sq_nn T
    have h5 := mul_nn hk0 hTT
    have hkT : (k : K) * T * (k * T) ≤ 1 := by
      have := sq_le_of_abs (x := (k : K) * T) (y := 1) (by grind) (by grind); grind
    -- the real part stays between 1/2 and 1
    have r1 : (cpow T k).1 ≤ 1 := by
      have : 0 ≤ ((k : K) * k - k) * (T * T) := by
        cases k with
        | zero => rw [cast_zero]; grind
        | succ n =>
          have hn := cast_nn (K := K) n
          have := mul_nn (mul_nn hn (cast_nn (K := K) (n + 1))) hTT
          rw [cast_succ] at this ⊢; grind
      grind
    have r2 : 1 ≤ 2 * (cpow T k).1 := by grind
    have m1 := mul_le_mul_l hT r1
    have m2 := mul_le_mul_l hT r2
    have m3 := mul_le_mul_l hT h1
    have m4 := mul_le_mul_l hT h2
    simp only [cpow]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `(k² - k) T² ≥ 0` for natural `k`. -/
theorem kk_nn (T : K) (k : Nat) : 0 ≤ ((k : K) * k - k) * (T * T) := by
  cases k with
  | zero => rw [cast_zero]; grind
  | succ n =>
    have := mul_nn (mul_nn (cast_nn (K := K) n) (cast_nn (K := K) (n + 1))) (sq_nn T)
    rw [cast_succ] at this ⊢; grind

/-- Bernoulli from both sides for `(1 + T²)^l`. -/
theorem gpow_bounds {T : K} {l : Nat} (hl : 2 * (l : K) * (T * T) ≤ 1) :
    1 + l * (T * T) ≤ (1 + T * T) ^ l ∧ (1 + T * T) ^ l ≤ 1 + 2 * l * (T * T) := by
  have hTT := sq_nn T
  induction l with
  | zero => rw [pow_zero', cast_zero]; grind
  | succ l ih =>
    rw [cast_succ] at hl ⊢
    have hl0 := mul_nn (cast_nn (K := K) l) hTT
    obtain ⟨h1, h2⟩ := ih (by grind)
    rw [pow_succ']
    have m1 := mul_le_mul_l (show 0 ≤ 1 + T * T by grind [one_pos (K := K)]) h1
    have m2 := mul_le_mul_l (show 0 ≤ 1 + T * T by grind [one_pos (K := K)]) h2
    have m3 := mul_le_mul_l hTT (show 2 * (l : K) * (T * T) ≤ 1 by grind)
    have m4 := mul_nn hTT hl0
    constructor <;> grind

/-- Rows `(1 + iT)^i` of the chain family. -/
def spiralP (m : Nat) (T : K) (i : Fin m) : Fin 2 → K := pair (cpow T i).1 (cpow T i).2

/-- Columns `(1 + iT)^j / |1 + iT|^(2j)` of the chain family. -/
def spiralQ (m : Nat) (T : K) (j : Fin m) : Fin 2 → K :=
  pair ((cpow T j).1 * ((1 + T * T) ^ j.val)⁻¹) ((cpow T j).2 * ((1 + T * T) ^ j.val)⁻¹)

theorem spiral_dot (m : Nat) (T : K) (i j : Fin m) :
    dot (spiralP m T i) (spiralQ m T j) = cdot T i j * ((1 + T * T) ^ j.val)⁻¹ := by
  unfold spiralP spiralQ cdot; rw [dot_pair]; grind

theorem gpos (T : K) (n : Nat) : 0 < (1 + T * T) ^ n :=
  pow_pos' (by have := sq_nn T; grind [one_pos (K := K)]) n

/-- Below the diagonal the entry is the real part of `(1 + iT)^k`. -/
theorem spiral_below (m : Nat) (T : K) (i j : Fin m) (k : Nat) (h : i.val = j.val + k) :
    dot (spiralP m T i) (spiralQ m T j) = (cpow T k).1 := by
  rw [spiral_dot, h, cdot_shift]
  have hp := gpos T j.val
  have : (1 + T * T) ^ j.val * ((1 + T * T) ^ j.val)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  generalize (1 + T * T) ^ j.val = X at *
  grind

/-- Above the diagonal it is the same real part divided by `(1 + T²)^l`. -/
theorem spiral_above (m : Nat) (T : K) (i j : Fin m) (l : Nat) (h : j.val = i.val + l) :
    (1 + T * T) ^ l * dot (spiralP m T i) (spiralQ m T j) = (cpow T l).1 := by
  rw [spiral_dot, h, cdot_comm, cdot_shift, pow_add']
  have hp := gpos T i.val
  have hq := gpos T l
  have : (1 + T * T) ^ i.val * (1 + T * T) ^ l * ((1 + T * T) ^ i.val * (1 + T * T) ^ l)⁻¹ = 1 :=
    Field.mul_inv_cancel (by have := mul_pos' hp hq; grind)
  generalize (1 + T * T) ^ i.val = X at *
  generalize (1 + T * T) ^ l = Y at *
  generalize (X * Y)⁻¹ = Z at *
  grind

/-- `1⁴ + ... + x⁴` as a polynomial. -/
def p4 (x : K) : K := x * (x + 1) * (2 * x + 1) * (3 * x * x + 3 * x - 1) / 30

theorem p4_step (x : K) : p4 x - p4 (x - 1) = x * x * (x * x) := by unfold p4; grind

/-- Column sums of `(j - i)⁴` over `i < j`. -/
theorem quartic_col (j n : Nat) :
    (fsum fun i : Fin n => if i.val < j then ((j : K) - i.val) * ((j : K) - i.val) *
      (((j : K) - i.val) * ((j : K) - i.val)) else 0) =
      if n ≤ j then p4 (j : K) - p4 ((j : K) - n) else p4 (j : K) := by
  induction n with
  | zero => simp only [fsum, Nat.zero_le, ite_true]; rw [cast_zero]; unfold p4; grind
  | succ n ih =>
    simp only [fsum]
    have e : (fsum fun i : Fin n => if (i.castSucc).val < j then
      ((j : K) - (i.castSucc).val) * ((j : K) - (i.castSucc).val) *
      (((j : K) - (i.castSucc).val) * ((j : K) - (i.castSucc).val)) else 0) = _ := ih
    rw [e]
    simp only [Fin.val_last]
    rcases Nat.lt_trichotomy n j with h | h | h
    · rw [ite_eq_left (by omega : n ≤ j), ite_eq_left h, ite_eq_left (by omega : n + 1 ≤ j),
        cast_succ]
      have := p4_step ((j : K) - n)
      have e2 : (j : K) - (n + 1) = (j : K) - n - 1 := by grind
      rw [e2]; grind
    · subst h
      rw [ite_eq_left (Nat.le_refl _), ite_eq_right (by omega : ¬ n < n),
        ite_eq_right (by omega : ¬ n + 1 ≤ n)]
      unfold p4; grind
    · rw [ite_eq_right (by omega : ¬ n ≤ j), ite_eq_right (by omega : ¬ n < j),
        ite_eq_right (by omega : ¬ n + 1 ≤ j)]
      grind

theorem p4_sum (n : Nat) : (fsum fun j : Fin n => p4 (j.val : K)) =
    (n : K) * n * (n * n - 1) * (2 * (n * n) - 3) / 60 := by
  induction n with
  | zero => simp only [fsum]; rw [cast_zero]; grind
  | succ n ih =>
    simp only [fsum]
    have e : (fsum fun j : Fin n => p4 ((j.castSucc).val : K)) = _ := ih
    rw [e, cast_succ, Fin.val_last]
    unfold p4; grind

/-- **Upper half.** For `0 < T ≤ 1/m` an explicit competitor in the unit ball has excess at most
`2 m² T⁴` and squared error at least `m⁴ T⁴ / 4096`. Letting `T` shrink, no constant better than
`8192 / m²` survives near the target. -/
theorem chain_family {m : Nat} (hm : 2 ≤ m) {T : K} (hT : 0 < T) (hmT : (m : K) * T ≤ 1) :
    Fits (chainE m) (spiralP m T) (spiralQ m T) ∧
    err (unif K m) (unif K m) (spiralP m T) (spiralQ m T) ≤ 1 ∧
    (m : K) * m * (m * m) * (T * T * (T * T))
      ≤ 4096 * err (unif K m) (unif K m) (spiralP m T) (spiralQ m T) ∧
    gap (unif K m) (unif K m) (spiralP m T) (spiralQ m T)
      ≤ 2 * ((m : K) * m) * (T * T * (T * T)) := by
  have hT0 := Std.le_of_lt hT
  have hTT := sq_nn T
  have hm2 : (2 : K) ≤ m := by
    have := cast_le (K := K) hm
    rwa [show (2 : Nat) = 0 + 1 + 1 from rfl, cast_succ, cast_succ, cast_zero,
      show (0 : K) + 1 + 1 = 2 by grind] at this
  have hmp : (0 : K) < m := by grind [one_pos (K := K)]
  have hw : (m : K) * (m : K)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hwp := inv_pos' hmp
  have hkT : ∀ k : Nat, k < m → (k : K) * T ≤ 1 := by
    intro k hk
    have := mul_le_mul_l hT0 (cast_le (K := K) (Nat.le_of_lt hk)); grind
  have hT2 : 2 * T ≤ 1 := by have := mul_le_mul_l hT0 hm2; grind
  have hlT : ∀ k : Nat, k < m → 2 * (k : K) * (T * T) ≤ 1 := by
    intro k hk
    have := mul_le_mul_l hT0 (hkT k hk); grind
  have re01 : ∀ k : Nat, k < m → 0 ≤ (cpow T k).1 ∧ (cpow T k).1 ≤ 1 := by
    intro k hk
    obtain ⟨_, _, h3, h4⟩ := cpow_bounds hT0 (hkT k hk)
    have h5 := kk_nn T k
    have h6 := sq_le_of_abs (hkT k hk) (by
      have := mul_nn (cast_nn (K := K) k) hT0; grind [one_pos (K := K)])
    have h7 := mul_nn (cast_nn (K := K) k) hTT
    constructor <;> grind
  -- entries above the diagonal
  have above : ∀ (i j : Fin m) (l : Nat), j.val = i.val + l →
      0 ≤ dot (spiralP m T i) (spiralQ m T j) ∧
      (l : K) * l * (T * T) ≤ 8 * (1 - dot (spiralP m T i) (spiralQ m T j)) := by
    intro i j l h
    have hl : l < m := by omega
    have e := spiral_above m T i j l h
    obtain ⟨g1, g2⟩ := gpow_bounds (T := T) (l := l) (hlT l hl)
    have hg := gpos T l
    obtain ⟨_, _, h3, _⟩ := cpow_bounds hT0 (hkT l hl)
    have r := re01 l hl
    have h2 := hlT l hl
    have hl0 := mul_nn (cast_nn (K := K) l) hTT
    generalize (1 + T * T) ^ l = X at *
    generalize dot (spiralP m T i) (spiralQ m T j) = v at *
    have v0 : 0 ≤ v := by apply le_of_mul_le hg; grind
    refine ⟨v0, ?_⟩
    have hX2 : X ≤ 2 := by grind
    have hlow : (l : K) * l * (T * T) ≤ 4 * (X * (1 - v)) := by grind
    have hv1 : 0 ≤ 1 - v := by
      apply le_of_mul_le hg
      have := mul_nn (mul_nn (cast_nn (K := K) l) (cast_nn (K := K) l)) hTT
      grind
    have := mul_le_mul_l hv1 hX2
    grind
  have hfit : Fits (chainE m) (spiralP m T) (spiralQ m T) := by
    intro i j h
    rcases h with h | h
    · rw [spiral_below m T i j 0 (by omega)]; rfl
    · rw [spiral_below m T i j 1 h]; simp only [cpow]; grind
  refine ⟨hfit, ?_, ?_, ?_⟩
  · refine err_le_of_pointwise (chain_transport (by omega)) fun i j => ?_
    have : 0 ≤ dot (spiralP m T i) (spiralQ m T j) ∧ dot (spiralP m T i) (spiralQ m T j) ≤ 1 := by
      rcases Nat.le_total i.val j.val with h | h
      · obtain ⟨h1, h2⟩ := above i j (j.val - i.val) (by omega)
        have := mul_nn (mul_nn (cast_nn (K := K) (j.val - i.val))
          (cast_nn (K := K) (j.val - i.val))) hTT
        exact ⟨h1, by grind⟩
      · rw [spiral_below m T i j (i.val - j.val) (by omega)]
        exact re01 _ (by omega)
    have := sq_le_of_abs (x := dot (spiralP m T i) (spiralQ m T j) - 1) (y := 1)
      (by grind) (by grind)
    grind
  · -- lower bound on the error from the cells above the diagonal
    have h1 : (fsum fun i : Fin m => fsum fun j : Fin m => ((m : K)⁻¹ * (m : K)⁻¹ *
        (T * T * (T * T)) / 64) * (if i.val < j.val then ((j.val : K) - i.val) *
          ((j.val : K) - i.val) * (((j.val : K) - i.val) * ((j.val : K) - i.val)) else 0))
        ≤ err (unif K m) (unif K m) (spiralP m T) (spiralQ m T) := by
      refine fsum_mono fun i => fsum_mono fun j => ?_
      have hww := mul_nn (Std.le_of_lt hwp) (Std.le_of_lt hwp)
      split
      · rename_i hij
        obtain ⟨h1, h2⟩ := above i j (j.val - i.val) (by omega)
        have ec : ((j.val - i.val : Nat) : K) = (j.val : K) - i.val := by
          have : (j.val : K) = ((j.val - i.val : Nat) : K) + i.val := by
            rw [← cast_add]; congr 1; omega
          grind
        rw [ec] at h2
        have h3 := mul_nn (sq_nn ((j.val : K) - i.val)) hTT
        have h4 := sq_le_of_abs h2 (by grind)
        simp only [unif]
        have h5 := mul_le_mul_l hww h4
        grind
      · have := mul_nn hww (sq_nn (dot (spiralP m T i) (spiralQ m T j) - 1))
        simp only [unif]; grind
    have h2 : (fsum fun i : Fin m => fsum fun j : Fin m => ((m : K)⁻¹ * (m : K)⁻¹ *
        (T * T * (T * T)) / 64) * (if i.val < j.val then ((j.val : K) - i.val) *
          ((j.val : K) - i.val) * (((j.val : K) - i.val) * ((j.val : K) - i.val)) else 0))
        = ((m : K)⁻¹ * (m : K)⁻¹ * (T * T * (T * T)) / 64) *
          ((m : K) * m * (m * m - 1) * (2 * (m * m) - 3) / 60) := by
      rw [fsum_comm, ← p4_sum, ← fsum_mul]
      refine fsum_congr fun j => ?_
      rw [fsum_mul, quartic_col, ite_eq_right (by omega)]
    rw [h2] at h1
    have h3 : ((m : K)⁻¹ * (m : K)⁻¹ * (T * T * (T * T)) / 64) *
          ((m : K) * m * (m * m - 1) * (2 * (m * m) - 3) / 60)
        = (T * T * (T * T)) * ((m * m - 1) * (2 * (m * m) - 3)) / 3840 := by grind
    rw [h3] at h1
    have hmm : 4 ≤ (m : K) * m := by
      have := mul_nn (show 0 ≤ (m : K) - 2 by grind) (show 0 ≤ (m : K) + 2 by grind); grind
    have h4 : (m : K) * m * (m * m) * 15 ≤ 16 * ((m * m - 1) * (2 * (m * m) - 3)) := by
      have := mul_nn (show 0 ≤ (m : K) * m - 4 by grind) (show 0 ≤ 17 * ((m : K) * m) - 12 by grind)
      grind
    have h5 := mul_le_mul_l (sq_nn (T * T)) h4
    grind
  · -- upper bound on the excess
    have hn : ∀ i : Fin m, nsq (spiralP m T i) + nsq (spiralQ m T i) - 2
        ≤ 4 * ((m : K) * m) * (T * T * (T * T)) := by
      intro i
      have e1 : nsq (spiralP m T i) = (1 + T * T) ^ i.val := by
        have := cdot_shift T i.val 0
        unfold nsq spiralP; rw [dot_pair]
        unfold cdot at this; simp only [Nat.add_zero, cpow] at this; grind
      have hg := gpos T i.val
      have hi : (1 + T * T) ^ i.val * ((1 + T * T) ^ i.val)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
      have e2 : nsq (spiralQ m T i) = ((1 + T * T) ^ i.val)⁻¹ := by
        have h0 : nsq (spiralQ m T i) = nsq (spiralP m T i) *
            (((1 + T * T) ^ i.val)⁻¹ * ((1 + T * T) ^ i.val)⁻¹) := by
          unfold nsq spiralQ spiralP; rw [dot_pair, dot_pair]; grind
        rw [h0, e1]
        generalize (1 + T * T) ^ i.val = X at *
        grind
      rw [e1, e2]
      obtain ⟨g1, g2⟩ := gpow_bounds (T := T) (l := i.val) (hlT _ i.isLt)
      have hi0 := mul_nn (cast_nn (K := K) i.val) hTT
      have him := mul_le_mul_l hTT (cast_le (K := K) (Nat.le_of_lt i.isLt))
      have hip := inv_pos' hg
      generalize (1 + T * T) ^ i.val = X at *
      have h1 : X - 1 ≤ 2 * (m * (T * T)) := by grind
      have h2 := sq_le_of_abs h1 (by grind)
      have h3 : X⁻¹ ≤ 1 := by
        apply le_of_mul_le hg; grind
      have h4 := mul_le_mul_l (sq_nn (X - 1)) h3
      have h5 : X + X⁻¹ - 2 = (X - 1) * (X - 1) * X⁻¹ := by grind
      grind
    have h1 := fsum_mono hn
    rw [fsum_const, fsum_sub, fsum_add, fsum_const] at h1
    unfold gap unif
    rw [fsum_mul, fsum_mul]
    have h2 := mul_le_mul_l (Std.le_of_lt hwp) h1
    have e : ∀ z : K, (m : K)⁻¹ * (m * z) = z := by intro z; grind
    rw [e, show ∀ a b : K, (m : K)⁻¹ * (a + b - m * 2) = (m : K)⁻¹ * a + (m : K)⁻¹ * b
      - (m : K)⁻¹ * (m * 2) by intro a b; grind, e] at h2
    generalize fsum (fun i => nsq (spiralP m T i)) = s at *
    generalize fsum (fun i => nsq (spiralQ m T i)) = t at *
    generalize T * T * (T * T) = u at *
    grind

/-- **The chain modulus is of order `m⁻²`.** With absolute constants, `‖X - M‖² ≤ 324 m² η`
always holds in the unit ball, and `m² η ≤ 8192 ‖X - M‖²` is attained by some `X ≠ M` in it. -/
theorem chain_modulus {m : Nat} (hm : 2 ≤ m) :
    (∀ (d : Nat) (P Q : Fin m → Fin d → K), Fits (chainE m) P Q →
      err (unif K m) (unif K m) P Q ≤ 1 → err (unif K m) (unif K m) P Q
        ≤ 324 * ((m : K) * m) * gap (unif K m) (unif K m) P Q) ∧
    ∃ P Q : Fin m → Fin 2 → K, Fits (chainE m) P Q ∧
      0 < err (unif K m) (unif K m) P Q ∧ err (unif K m) (unif K m) P Q ≤ 1 ∧
      (m : K) * m * gap (unif K m) (unif K m) P Q ≤ 8192 * err (unif K m) (unif K m) P Q := by
  refine ⟨fun d P Q => chain_lower (by omega), ?_⟩
  have hmp : (0 : K) < m := cast_pos (by omega)
  have hw : (m : K) * (m : K)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hT := inv_pos' hmp
  obtain ⟨h1, h2, h3, h4⟩ := chain_family hm hT (Std.le_of_eq hw)
  have hmm := mul_pos' hmp hmp
  have h5 := mul_pos' (mul_pos' hmm hmm) (mul_pos' (mul_pos' hT hT) (mul_pos' hT hT))
  have h6 := mul_le_mul_l (Std.le_of_lt hmm) h4
  refine ⟨_, _, h1, by grind, h2, by grind⟩

/-- The chain mask is connected. -/
theorem chain_connected {m : Nat} : AllReach (Adj (chainE m)) := by
  have hz : ∀ k (h0 : 0 < m) (hk : k < m), Reach (Adj (chainE m)) (.inl ⟨0, h0⟩) (.inl ⟨k, hk⟩) := by
    intro k h0
    induction k with
    | zero => intro hk; exact ⟨0, .nil _⟩
    | succ k ih =>
      intro hk
      obtain ⟨n, hp⟩ := ih (by omega)
      have s1 : Adj (chainE m) (.inl ⟨k, by omega⟩) (.inr ⟨k, by omega⟩) := .inl rfl
      have s2 : Adj (chainE m) (.inr ⟨k, by omega⟩) (.inl ⟨k + 1, hk⟩) := .inr rfl
      exact ⟨n + 1 + 1, .snoc (.snoc hp s1) s2⟩
  have hz' : ∀ (h0 : 0 < m) v, Reach (Adj (chainE m)) (.inl ⟨0, h0⟩) v := by
    intro h0 v
    cases v with
    | inl i => exact hz i.val h0 i.isLt
    | inr j =>
      obtain ⟨n, hp⟩ := hz j.val h0 j.isLt
      have s1 : Adj (chainE m) (.inl j) (.inr j) := .inl rfl
      exact ⟨n + 1, .snoc hp s1⟩
  intro u v
  have h0 : 0 < m := by
    cases u with
    | inl i => exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    | inr i => exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  obtain ⟨n1, h1⟩ := hz' h0 u
  obtain ⟨n2, h2⟩ := hz' h0 v
  exact ⟨n1 + n2, (h1.symm Adj.symm).append h2⟩

/-- The chain sits in the quadratic case: its mask is connected and has a tight cut. -/
theorem chain_growth {m : Nat} (hm : 2 ≤ m) (r s : Nat) :
    Growth (chainE m) (unif K m) (unif K m) r s ↔ 2 * s ≤ r := by
  have T := chain_transport (K := K) (show 0 < m by omega)
  refine growth_tight_iff T chain_connected ?_ r s
  rw [strong_iff_no_tight_cut T]
  refine fun h => h ⟨fun i => decide (i.val = 0), fun j => decide (j.val = 0), ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨0, by omega⟩, by simp⟩
  · exact ⟨⟨1, by omega⟩, by simp⟩
  · intro i j hE hi
    simp only [decide_eq_true_eq] at hi ⊢
    rcases hE with h | h <;> omega
  · rfl

end
end QuotientDichotomy
