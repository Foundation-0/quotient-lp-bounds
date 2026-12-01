/-
Erdos142SA Challenge specification module (pure Init, zero axioms).
Erdos #142 only: 3-AP-free subsets of {0, ..., N-1} (as 0/1 indicator vectors)
and the Sherali-Adams level-1 `7 * sumTo N x <= 4 * N` bound specifications for
N = 11, 12, 14. Problem specifications are isolated from solution proofs.
-/

namespace Erdos142SA.Challenge

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

def is3APFree (N : Nat) (x : Nat → Int) : Prop :=
  (∀ i, i < N → x i = 0 ∨ x i = 1) ∧
  (∀ a d, 0 < d → a + 2 * d < N → x a + x (a + d) + x (a + 2 * d) ≤ 2)

def spec_sa_bound_N11 : Prop :=
  ∀ x : Nat → Int, is3APFree 11 x → 7 * sumTo 11 x ≤ 4 * 11

def spec_sa_bound_N12 : Prop :=
  ∀ x : Nat → Int, is3APFree 12 x → 7 * sumTo 12 x ≤ 4 * 12

def spec_sa_bound_N14 : Prop :=
  ∀ x : Nat → Int, is3APFree 14 x → 7 * sumTo 14 x ≤ 4 * 14

end Erdos142SA.Challenge
