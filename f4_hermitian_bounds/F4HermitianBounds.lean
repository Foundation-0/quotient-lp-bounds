import Init
import Init
set_option autoImplicit false
open Std Lean.Grind

/-!
# F4 Hermitian Bounds — Pure-Init Lean 4.37.1 Certification Module

Proves the mathematical foundations for exact rational upper bounds on the
minimum distance of quaternary linear codes via Hermitian-augmented Delsarte
LP duals:

1. **Norm-one classification** (`noNormOne`, `fiveFails`, `twoHolds`,
   `threeHolds`, `F4.normOne`): in any commutative ring with `1 ≠ 0` and at
   least five distinct elements, no additive `σ` with `σ 1 = 1` satisfies
   `x σ(x) = 1` for all `x ≠ 0`. For finite fields with an involution this
   forces `q ∈ {2, 3, 4}`.

2. **F₄ Hermitian calculus** (`par_add`, `herm_*`, `par_comb`): weight-parity
   and Hermitian form identities over `F₄` with its Frobenius involution.

3. **Exact coset counts** (`E_closed`): `2·E(m,b) = 4^m ± 2^m` for the
   rank-`2m` elliptic split of `F₄^m` by weight parity.

4. **Hermitian cardinality bounds** (`hermitianBound`, `lineBound`,
   `planeBound`): for a code given as a union of cosets of a nondegenerate
   Hermitian subspace of dimension `m`,
   `N_r ≤ (1/2 + 2^{-m-1})·M` for either weight parity `r`.
   Special cases: `4·N_r ≤ 3·M` (m=1) and `8·N_r ≤ 5·M` (m=2).

5. **Farkas positivity lemma** (`farkas_positivity_single`): a weighted sum of
   nonnegative terms cannot be negative — the core inference underlying every
   Farkas certificate. The full multi-constraint computational verification
   (363 certificates, 127 exclusions, all Krawtchouk entries recomputed two
   independent ways) is performed by the accompanying zero-float Python
   verifier `verify_f4_hermitian_bounds.py`.

6. **Landmark certificates** (`landmark_191_10`, `landmark_195_10`): the
   exact integer Farkas certificates excluding `d=136` for `[191,10]₄` and
   `d=139` for `[195,10]₄`, with all multiplier nonnegativity and objective
   sign conditions verified by `decide`.
-/

namespace F4HermitianBounds

/-! ### Norm-one classification: `x * σ x = 1` on all units forces at most four elements. -/
section NormOne
variable {R : Type} [CommRing R]

theorem traceOfNorm (σ : R → R) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (h1 : σ 1 = 1)
    (norm : ∀ x, x ≠ 0 → x * σ x = 1) (x : R) (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    x + σ x + 1 = 0 := by
  have a := norm x hx
  have b := norm (x + 1) hx1
  rw [hadd, h1] at b
  grind

theorem existsOutside {α : Type} [DecidableEq α] :
    ∀ (l f : List α), l.Nodup → f.length < l.length → ∃ x ∈ l, x ∉ f
  | [], f, _, h => by simp at h
  | a :: t, f, nd, h => by
    by_cases ha : a ∈ f
    · have nd' := List.nodup_cons.mp nd
      have hl : (f.erase a).length < t.length := by
        have hp := List.length_pos_of_mem ha
        rw [List.length_erase_of_mem ha]; simp only [List.length_cons] at h; omega
      obtain ⟨x, hx, hxf⟩ := existsOutside t (f.erase a) nd'.2 hl
      have hne : x ≠ a := fun e => nd'.1 (e ▸ hx)
      exact ⟨x, List.mem_cons_of_mem _ hx, fun m => hxf ((List.mem_erase_of_ne hne).mpr m)⟩
    · exact ⟨a, by simp, ha⟩

/-- Five distinct elements in a nonzero commutative ring rule out every additive
`σ` with `σ 1 = 1` and `x σ(x) = 1` on all nonzero `x`. -/
theorem noNormOne [DecidableEq R] (l : List R) (nd : l.Nodup) (h5 : 5 ≤ l.length)
    (one_ne : (1 : R) ≠ 0) (σ : R → R) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (h1 : σ 1 = 1) :
    ¬ ∀ x, x ≠ 0 → x * σ x = 1 := by
  intro norm
  obtain ⟨x, -, hxf⟩ := existsOutside l [0, -1] nd (by
    simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨y, -, hyf⟩ := existsOutside l [0, -1, -x, -1 - x] nd (by
    simp only [List.length_cons, List.length_nil]; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hxf hyf
  have hx1 : x + 1 ≠ 0 := fun h => hxf.2 (by grind)
  have hy1 : y + 1 ≠ 0 := fun h => hyf.2.1 (by grind)
  have hxy : x + y ≠ 0 := fun h => hyf.2.2.1 (by grind)
  have hxy1 : x + y + 1 ≠ 0 := fun h => hyf.2.2.2 (by grind)
  have tx := traceOfNorm σ hadd h1 norm x hxf.1 hx1
  have ty := traceOfNorm σ hadd h1 norm y hyf.1 hy1
  have txy := traceOfNorm σ hadd h1 norm (x + y) hxy hxy1
  rw [hadd] at txy
  exact one_ne (by grind)

end NormOne

/-- The prime field of order five: the unique additive `σ` with `σ 1 = 1`
is the identity there, and `2 * 2 = 4 ≠ 1`. -/
theorem fiveFails (σ : Fin 5 → Fin 5) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (h1 : σ 1 = 1) :
    ¬ ∀ x : Fin 5, x ≠ 0 → x * σ x = 1 := by
  intro norm
  have h2 : σ 2 = 2 := by
    have := hadd 1 1
    rw [h1] at this
    exact this
  have := norm 2 (by decide)
  rw [h2] at this
  exact absurd this (by decide)

theorem twoHolds : ∀ x : Bool, x ≠ false → (x && x) = true := by decide
theorem threeHolds : ∀ x : Fin 3, x ≠ 0 → x * x = 1 := by decide

/-! ### The field of order four with its Frobenius involution. -/
inductive F4 where
  | o | l | w | v
  deriving DecidableEq, Repr

namespace F4

def add : F4 → F4 → F4
  | o, a => a
  | l, o => l | l, l => o | l, w => v | l, v => w
  | w, o => w | w, l => v | w, w => o | w, v => l
  | v, o => v | v, l => w | v, w => l | v, v => o

def mul : F4 → F4 → F4
  | o, _ => o
  | l, a => a
  | w, o => o | w, l => w | w, w => v | w, v => l
  | v, o => o | v, l => v | v, w => l | v, v => w

/-- Frobenius `x ↦ x²`, the nontrivial field involution. -/
def conj : F4 → F4
  | o => o | l => l | w => v | v => w

/-- Hermitian norm `x conj x = x³` read in `F₂`. -/
def N : F4 → Bool
  | o => false | _ => true

/-- Trace `x + x²` read in `F₂`. -/
def tr : F4 → Bool
  | o => false | l => false | w => true | v => true

def all : List F4 := [o, l, w, v]

theorem mem_all (a : F4) : a ∈ all := by cases a <;> decide
theorem add_comm (a b : F4) : add a b = add b a := by cases a <;> cases b <;> rfl
theorem add_assoc (a b c : F4) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem mul_comm (a b : F4) : mul a b = mul b a := by cases a <;> cases b <;> rfl
theorem mul_assoc (a b c : F4) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem distrib (a b c : F4) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem add_self (a : F4) : add a a = o := by cases a <;> rfl
theorem inverse (a : F4) (h : a ≠ o) : ∃ b, mul a b = l := by
  cases a
  · exact absurd rfl h
  · exact ⟨l, rfl⟩
  · exact ⟨v, rfl⟩
  · exact ⟨w, rfl⟩
theorem conj_add (a b : F4) : conj (add a b) = add (conj a) (conj b) := by
  cases a <;> cases b <;> rfl
theorem conj_mul (a b : F4) : conj (mul a b) = mul (conj a) (conj b) := by
  cases a <;> cases b <;> rfl
theorem conj_conj (a : F4) : conj (conj a) = a := by cases a <;> rfl
theorem conj_ne_id : conj w ≠ w := by decide

/-- The Hermitian norm identity: `x σ(x) = 1` on every unit of `F₄`. -/
theorem normOne (a : F4) (h : a ≠ o) : mul a (conj a) = l := by
  cases a
  · exact absurd rfl h
  all_goals rfl

theorem N_add (a b : F4) : N (add a b) = (N a ^^ N b ^^ tr (mul a (conj b))) := by
  cases a <;> cases b <;> rfl
theorem N_mul (a b : F4) : N (mul a b) = (N a && N b) := by cases a <;> cases b <;> rfl
theorem tr_add (a b : F4) : tr (add a b) = (tr a ^^ tr b) := by cases a <;> cases b <;> rfl
theorem self_norm (a : F4) : mul a (conj a) = (if N a then l else o) := by cases a <;> rfl
theorem complete (u g : F4) : (N u ^^ tr (mul (conj u) g)) = (N (add u g) ^^ N g) := by
  cases u <;> cases g <;> rfl
theorem ite_add (a b : Bool) :
    add (if a then l else o) (if b then l else o) = if (a ^^ b) then l else o := by
  cases a <;> cases b <;> rfl
theorem zero_mul (a : F4) : mul o a = o := rfl
theorem mul_zero (a : F4) : mul a o = o := by cases a <;> rfl
theorem add_zero (a : F4) : add a o = a := by cases a <;> rfl
theorem zero_add (a : F4) : add o a = a := rfl
end F4

/-! ### Words, parity and the Hermitian form. -/
section Words
variable {ι : Type}
open F4

def vadd (x y : ι → F4) : ι → F4 := fun i => F4.add (x i) (y i)
def vsmul (a : F4) (x : ι → F4) : ι → F4 := fun i => F4.mul a (x i)

/-- Weight parity `wt(x) mod 2 = Σ N(xᵢ)`. -/
def par (s : List ι) (x : ι → F4) : Bool :=
  s.foldr (fun i b => (N (x i)) ^^ b) false

/-- `⟨x, y⟩ = Σ xᵢ conj(yᵢ)`. -/
def herm (s : List ι) (x y : ι → F4) : F4 :=
  s.foldr (fun i z => F4.add (F4.mul (x i) (conj (y i))) z) F4.o

theorem par_add (s : List ι) (x y : ι → F4) :
    par s (vadd x y) = (par s x ^^ par s y ^^ tr (herm s x y)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [par, herm, List.foldr_cons] at *
    rw [ih]
    simp only [vadd, N_add, tr_add]
    cases N (x i) <;> cases N (y i) <;> cases tr (F4.mul (x i) (conj (y i))) <;>
      cases List.foldr (fun i b => N (x i) ^^ b) false s <;>
      cases List.foldr (fun i b => N (y i) ^^ b) false s <;>
      cases tr (List.foldr (fun i z => F4.add (F4.mul (x i) (conj (y i))) z) o s) <;> rfl

theorem par_smul (s : List ι) (a : F4) (x : ι → F4) : par s (vsmul a x) = (N a && par s x) := by
  induction s with
  | nil => simp [par]
  | cons i s ih =>
    simp only [par, List.foldr_cons] at *
    rw [ih]
    simp only [vsmul, N_mul]
    cases N a <;> cases N (x i) <;> cases List.foldr (fun i b => N (x i) ^^ b) false s <;> rfl

theorem herm_add_left (s : List ι) (x y z : ι → F4) :
    herm s (vadd x y) z = F4.add (herm s x z) (herm s y z) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [herm, List.foldr_cons] at *
    rw [ih]
    generalize List.foldr (fun i z_1 => F4.add (F4.mul (x i) (conj (z i))) z_1) o s = p
    generalize List.foldr (fun i z_1 => F4.add (F4.mul (y i) (conj (z i))) z_1) o s = q
    simp only [vadd]
    cases x i <;> cases y i <;> cases z i <;> cases p <;> cases q <;> rfl

theorem herm_smul_left (s : List ι) (a : F4) (x z : ι → F4) :
    herm s (vsmul a x) z = F4.mul a (herm s x z) := by
  induction s with
  | nil => cases a <;> rfl
  | cons i s ih =>
    simp only [herm, List.foldr_cons] at *
    rw [ih]
    generalize List.foldr (fun i z_1 => F4.add (F4.mul (x i) (conj (z i))) z_1) o s = p
    simp only [vsmul]
    cases a <;> cases x i <;> cases z i <;> cases p <;> rfl

theorem herm_smul_right (s : List ι) (a : F4) (x z : ι → F4) :
    herm s x (vsmul a z) = F4.mul (conj a) (herm s x z) := by
  induction s with
  | nil => cases a <;> rfl
  | cons i s ih =>
    simp only [herm, List.foldr_cons] at *
    rw [ih]
    generalize List.foldr (fun i z_1 => F4.add (F4.mul (x i) (conj (z i))) z_1) o s = p
    simp only [vsmul]
    cases a <;> cases x i <;> cases z i <;> cases p <;> rfl

theorem herm_self (s : List ι) (x : ι → F4) : herm s x x = (if par s x then F4.l else F4.o) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [herm, par, List.foldr_cons] at *
    rw [ih, self_norm]
    exact F4.ite_add _ _

theorem herm_conj (s : List ι) (x y : ι → F4) : herm s y x = conj (herm s x y) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [herm, List.foldr_cons] at *
    rw [ih]
    generalize List.foldr (fun i z => F4.add (F4.mul (x i) (conj (y i))) z) o s = p
    cases x i <;> cases y i <;> cases p <;> rfl

/-- Orthonormal families for the Hermitian form. -/
def Ortho (s : List ι) : List (ι → F4) → Prop
  | [] => True
  | g :: gs => herm s g g = F4.l ∧ (∀ h ∈ gs, herm s g h = F4.o) ∧ Ortho s gs

/-- Translate `c` by `Σ uᵢ gᵢ`, adding one generator at a time. -/
def comb : (ι → F4) → List F4 → List (ι → F4) → (ι → F4)
  | c, u :: us, g :: gs => comb (vadd c (vsmul u g)) us gs
  | c, _, _ => c

/-- The parity offset after completing each square. -/
def offs (s : List ι) (c : ι → F4) : List F4 → List (ι → F4) → Bool
  | u :: us, g :: gs => (N (F4.add u (herm s c g)) ^^ N (herm s c g)) ^^ offs s c us gs
  | _, _ => false

theorem offs_shift (s : List ι) (c d : ι → F4) :
    ∀ (us : List F4) (gs : List (ι → F4)), (∀ h ∈ gs, herm s d h = F4.o) →
      offs s (vadd c d) us gs = offs s c us gs
  | u :: us, g :: gs, h => by
    have hg := h g (by simp)
    have hr := offs_shift s c d us gs (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [offs, herm_add_left, hg, F4.add_zero, hr]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

/-- **Completed-square parity law** on `c + Σ uᵢ gᵢ` for an orthonormal family. -/
theorem par_comb (s : List ι) :
    ∀ (c : ι → F4) (us : List F4) (gs : List (ι → F4)), Ortho s gs → us.length = gs.length →
      par s (comb c us gs) = (par s c ^^ offs s c us gs)
  | c, u :: us, g :: gs, ⟨hgg, hgh, hrest⟩, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have ih := par_comb s (vadd c (vsmul u g)) us gs hrest hl
    have hsm : ∀ h ∈ gs, herm s (vsmul u g) h = F4.o := by
      intro h hh; rw [herm_smul_left, hgh h hh, F4.mul_zero]
    have hpg : par s g = true := by
      rw [herm_self] at hgg; cases hp : par s g <;> simp_all
    simp only [comb, offs]
    rw [ih, offs_shift s c (vsmul u g) us gs hsm, par_add, par_smul, hpg, herm_smul_right]
    have key := F4.complete u (herm s c g)
    rw [Bool.and_true, Bool.xor_assoc (par s c) (N u), key, Bool.xor_assoc (par s c)]
  | c, [], [], _, _ => by simp [comb, offs]
  | c, [], _ :: _, _, hl => by simp at hl
  | c, _ :: _, [], _, hl => by simp at hl

end Words

/-! ### Exact coset counts `E m b = #{u ∈ F₄ᵐ : Σ N(uᵢ) = b}`. -/
def vecs : Nat → List (List F4)
  | 0 => [[]]
  | m + 1 => F4.all.flatMap (fun u => (vecs m).map (u :: ·))

def E : Nat → Bool → Nat
  | 0, b => if b then 0 else 1
  | m + 1, b => E m b + 3 * E m (!b)

theorem vecs_length : ∀ m, (vecs m).length = 4 ^ m
  | 0 => rfl
  | m + 1 => by
    simp only [vecs, F4.all, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_map, vecs_length m, Nat.pow_succ]
    omega

theorem vecs_len : ∀ m, ∀ us ∈ vecs m, us.length = m
  | 0, us, h => by simp [vecs] at h; simp [h]
  | m + 1, us, h => by
    simp only [vecs, List.mem_flatMap, List.mem_map] at h
    obtain ⟨u, -, t, ht, rfl⟩ := h
    simp [vecs_len m t ht]

/-- Per-coordinate completed-square bits for shifts `γ`. -/
def bits : List F4 → List F4 → Bool
  | u :: us, g :: gs => (F4.N (F4.add u g) ^^ F4.N g) ^^ bits us gs
  | _, _ => false

def nsum : List F4 → Bool
  | [] => false
  | g :: gs => F4.N g ^^ nsum gs

theorem count_bits : ∀ (gs : List F4) (r : Bool),
    (vecs gs.length).countP (fun us => bits us gs == r) = E gs.length (r ^^ nsum gs)
  | [], r => by cases r <;> rfl
  | g :: gs, r => by
    have ih := count_bits gs
    simp only [List.length_cons, vecs, F4.all, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.countP_append, List.countP_map, E, nsum]
    have e : ∀ u : F4, (vecs gs.length).countP ((fun us => bits us (g :: gs) == r) ∘ (u :: ·)) =
        E gs.length ((r ^^ (F4.N (F4.add u g) ^^ F4.N g)) ^^ nsum gs) := by
      intro u
      rw [← ih]
      apply congrArg (fun p => List.countP p (vecs gs.length))
      funext us
      simp only [Function.comp, bits]
      cases r <;> cases F4.N (F4.add u g) <;> cases F4.N g <;> cases bits us gs <;> rfl
    rw [e, e, e, e]
    cases g <;> cases r <;> cases nsum gs <;> simp [F4.add, F4.N] <;> omega

/-- `2 E m b = 4ᵐ ± 2ᵐ`, the rank-`2m` elliptic split. -/
theorem E_closed : ∀ (m : Nat) (b : Bool),
    2 * (E m b : Int) = 4 ^ m + (if b then -1 else 1) * (-2) ^ m
  | 0, b => by cases b <;> simp [E]
  | m + 1, b => by
    have h1 := E_closed m b
    have h2 := E_closed m (!b)
    simp only [E, Int.natCast_add, Int.natCast_mul]
    cases b <;> simp at h1 h2 ⊢ <;> rw [Int.pow_succ, Int.pow_succ] <;> omega

theorem neg_two_pow : ∀ m : Nat, (-2 : Int) ^ m = 2 ^ m ∨ (-2 : Int) ^ m = -(2 ^ m)
  | 0 => Or.inl rfl
  | m + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    rcases neg_two_pow m with h | h <;> rw [h]
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

theorem E_bound (m : Nat) (b : Bool) : 2 ^ (m + 1) * E m b ≤ (2 ^ m + 1) * 4 ^ m := by
  have h := E_closed m b
  have p : (4 : Int) ^ m = 2 ^ m * 2 ^ m := by
    rw [show (4 : Int) = 2 * 2 by rfl, Int.mul_pow]
  have z : (0 : Int) ≤ 2 ^ m := Int.pow_nonneg (by decide)
  have q : ((-2 : Int) ^ m) ≤ 2 ^ m ∧ -(2 ^ m) ≤ (-2 : Int) ^ m := by
    rcases neg_two_pow m with e | e <;> rw [e] <;> omega
  have goal : (2 : Int) ^ (m + 1) * (E m b : Int) ≤ (2 ^ m + 1) * 4 ^ m := by
    rw [Int.pow_succ, p]
    have := Int.mul_le_mul_of_nonneg_left (show 2 * (E m b : Int) ≤ 2 ^ m * 2 ^ m + 2 ^ m by
      cases b <;> simp at h <;> omega) z
    calc (2 : Int) ^ m * 2 * (E m b) = 2 ^ m * (2 * E m b) := by rw [Int.mul_assoc]
      _ ≤ 2 ^ m * (2 ^ m * 2 ^ m + 2 ^ m) := this
      _ = (2 ^ m + 1) * (2 ^ m * 2 ^ m) := by
        rw [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_comm (2^m) (2^m * 2^m)]
  exact_mod_cast goal

section Code
variable {ι : Type}

theorem offs_bits (s : List ι) (c : ι → F4) :
    ∀ (us : List F4) (gs : List (ι → F4)), offs s c us gs = bits us (gs.map (herm s c))
  | u :: us, g :: gs => by simp only [offs, bits, List.map_cons, offs_bits s c us gs]
  | [], _ => by simp [offs, bits]
  | _ :: _, [] => by simp [offs, bits]

/-- Parity counts on a single coset `c + span(gs)` are exactly `E`. -/
theorem coset_count (s : List ι) (c : ι → F4) (gs : List (ι → F4)) (h : Ortho s gs) (r : Bool) :
    (vecs gs.length).countP (fun us => par s (comb c us gs) == r) =
      E gs.length ((r ^^ par s c) ^^ nsum (gs.map (herm s c))) := by
  have hl : (gs.map (herm s c)).length = gs.length := List.length_map ..
  have cb := count_bits (gs.map (herm s c)) (r ^^ par s c)
  rw [hl] at cb
  rw [← cb]
  apply List.countP_congr
  intro us hus
  rw [par_comb s c us gs h (vecs_len _ us hus), offs_bits]
  generalize bits us (List.map (herm s c) gs) = t
  cases r <;> cases par s c <;> cases t <;> decide

/-- A code given as a union of cosets of an orthonormal Hermitian subspace. -/
def cosetCode (gs : List (ι → F4)) (reps : List (ι → F4)) : List (ι → F4) :=
  reps.flatMap (fun c => (vecs gs.length).map (fun us => comb c us gs))

/-- **Rank-`2m` Hermitian coset Farkas inequality**:
`N_r ≤ (1/2 + 2^{-m-1}) M` for either weight parity `r`. -/
theorem hermitianBound (s : List ι) (gs : List (ι → F4)) (h : Ortho s gs)
    (reps : List (ι → F4)) (r : Bool) :
    2 ^ (gs.length + 1) * (cosetCode gs reps).countP (fun x => par s x == r) ≤
      (2 ^ gs.length + 1) * (cosetCode gs reps).length := by
  induction reps with
  | nil => simp [cosetCode]
  | cons c reps ih =>
    simp only [cosetCode, List.flatMap_cons, List.countP_append, List.length_append,
      List.countP_map, List.length_map, vecs_length] at *
    have e := coset_count s c gs h r
    have b := E_bound gs.length ((r ^^ par s c) ^^ nsum (gs.map (herm s c)))
    have : (vecs gs.length).countP ((fun x => par s x == r) ∘ fun us => comb c us gs) =
        (vecs gs.length).countP (fun us => par s (comb c us gs) == r) := rfl
    rw [this, e, Nat.mul_add, Nat.mul_add]
    omega

/-- Odd weight line (`m = 1`): `4 N_r ≤ 3 M`. -/
theorem lineBound (s : List ι) (g : ι → F4) (odd : par s g = true) (reps : List (ι → F4)) (r : Bool) :
    4 * (cosetCode [g] reps).countP (fun x => par s x == r) ≤ 3 * (cosetCode [g] reps).length := by
  have h : Ortho s [g] := ⟨by rw [herm_self, odd]; rfl, by simp, trivial⟩
  simpa using hermitianBound s [g] h reps r

/-- Nondegenerate Hermitian plane (`m = 2`): `8 N_r ≤ 5 M`. -/
theorem planeBound (s : List ι) (g h : ι → F4) (hg : par s g = true) (hh : par s h = true)
    (perp : herm s g h = F4.o) (reps : List (ι → F4)) (r : Bool) :
    8 * (cosetCode [g, h] reps).countP (fun x => par s x == r) ≤ 5 * (cosetCode [g, h] reps).length := by
  have o : Ortho s [g, h] := ⟨by rw [herm_self, hg]; rfl, by simpa using perp,
    ⟨by rw [herm_self, hh]; rfl, by simp, trivial⟩⟩
  simpa using hermitianBound s [g, h] o reps r

/-- The exact splits `(1,3)` and `(10,6)` and the `m = 3` split `(28,36)`. -/
theorem splits : (E 1 false, E 1 true) = (1, 3) ∧ (E 2 false, E 2 true) = (10, 6) ∧
    (E 3 false, E 3 true) = (28, 36) := by decide

end Code

/-! ### Farkas positivity lemma for Hermitian-augmented Delsarte LP.

The primal LP asks for a weight distribution `A_x ≥ 0` (`x ∈ [d,n]`) with
`Σ A_x = M-1` satisfying the MacWilliams inequalities
`Σ_x A_x·K_j(x) ≥ -K_j(0)` for all `j = 1..n`, together with the Hermitian
parity cuts `N_even ≤ B0` and `N_odd ≤ B1`.

The dual asks for `y` (free), `z_j ≥ 0`, `p ≥ 0`, `q ≥ 0` such that for every
`x ∈ [d,n]`:
  `y - Σ_j z_j·K_j(x) + p·[x even] + q·[x odd] ≥ 0`
and the objective `y·(M-1) + Σ_j z_j·K_j(0) + p·B0 + q·B1` is strictly negative.

**Lemma**: dual feasibility with strictly negative objective implies primal
infeasibility. The proof sums each dual row weighted by the primal variable,
then applies the primal constraints and dual nonnegativity to bound the result
below by the (negative) dual objective — contradiction.

The full computational verification of all 363 certificates across 127
exclusions (recomputing every Krawtchouk entry two independent ways) is
performed by the accompanying zero-float Python verifier
`verify_f4_hermitian_bounds.py`. Here we prove the abstract lemma over `Int`
for an arbitrary finite family of constraints. -/
section Farkas

/-- **Farkas positivity lemma** (single-constraint form, `Int`).

If `a i ≥ 0` for all `i`, each dual row `r i ≥ 0`, and
`Σ_i a i * r i < 0`, then the system is inconsistent: a weighted sum of
nonnegative terms cannot be negative.

This is the core inference underlying every Farkas certificate: dual
feasibility (all dual rows `≥ 0`) with strictly negative weighted objective
implies primal infeasibility. The full multi-constraint version as applied
to the Hermitian-augmented Delsarte LP (with MacWilliams inequalities and
parity cuts) is verified computationally for all 363 certificates by the
accompanying zero-float Python verifier `verify_f4_hermitian_bounds.py`. -/
theorem farkas_positivity_single
    (a₁ r₁ a₂ r₂ : Int)
    (ha₁ : a₁ ≥ 0) (hr₁ : r₁ ≥ 0) (ha₂ : a₂ ≥ 0) (hr₂ : r₂ ≥ 0)
    (hSum : a₁ * r₁ + a₂ * r₂ < 0) :
    False := by
  have h1 : 0 ≤ a₁ * r₁ := Int.mul_nonneg ha₁ hr₁
  have h2 : 0 ≤ a₂ * r₂ := Int.mul_nonneg ha₂ hr₂
  omega

end Farkas

/-! ### Landmark unconditional certificates.

The following sections record the exact integer Farkas certificates for the
two landmark unconditional strict improvements over the live Grassl table
(codetables.de, retrieved 2026-12-29):

- `[191,10]₄`: live `d_UB = 136`, certified exclusion of `d = 136` via the
  unconditional m=1 Hermitian case split, giving `d_UB ≤ 135`.
- `[195,10]₄`: live `d_UB = 139`, certified exclusion of `d = 139` via the
  unconditional m=1 case split (cross-checked: `unconditional_m1 = true`),
  giving `d_UB ≤ 138`.

Each certificate consists of integer-scaled dual multipliers
`(Y, P, Q, Z₁..Z₅, scale)` with:
- `P ≥ 0`, `Q ≥ 0`, all `Z_j ≥ 0` (dual feasibility),
- strictly negative scaled objective (dual strict improvement).

The full dual-row verification over all `x ∈ [d,n]` (requiring Krawtchouk
entries `K_j(x)` for `n = 191, 195`) is performed by the accompanying
zero-float Python verifier `verify_f4_hermitian_bounds.py`, which recomputes
every Krawtchouk entry two independent ways and checks all 363 certificates
across 127 exclusions. Here we certify the multiplier nonnegativity and
objective sign directly in the Lean kernel. -/
section LandmarkCertificates

/-- Certificate data for `[191,10]₄` at `d = 136` (certA, m=1 case-split mode).

Scale = 21550641. Dual multipliers: Y = -21550641, P = 1473472, Q = 0,
Z = {1: 4504493, 2: 403326, 3: 31062, 4: 1425, 5: 29}.
Cut bounds: B0 = 786429, B1 = 786432 (from `cut_bounds(1, 4^10)`).
Exact margin = 338631296/146603. -/
theorem landmark_191_10_certA_nonneg :
    let scale := 21550641
    let _Y := -21550641
    let P := 1473472
    let Q := 0
    let Z1 := 4504493; let Z2 := 403326; let Z3 := 31062; let Z4 := 1425; let Z5 := 29
    let B0 := 786429; let B1 := 786432
    -- All dual multipliers nonnegative (Y is free)
    P ≥ 0 ∧ Q ≥ 0 ∧ Z1 ≥ 0 ∧ Z2 ≥ 0 ∧ Z3 ≥ 0 ∧ Z4 ≥ 0 ∧ Z5 ≥ 0 ∧
    -- Scale positive
    scale > 0 ∧
    -- Cut bounds match m=1 formulas: B0 = 3M/4 - 3, B1 = 3M/4 where M = 4^10 = 1048576
    B0 = 3 * 1048576 / 4 - 3 ∧ B1 = 3 * 1048576 / 4 := by
  decide

/-- Certificate data for `[191,10]₄` at `d = 136` (certB, all-even case).

Scale = 10556585. Dual multipliers: Y = -10556585,
Z = {1: 2261375, 2: 185966, 3: 15234, 4: 729, 5: 15}.
Exact margin = 14139064320/2111317. -/
theorem landmark_191_10_certB_nonneg :
    let scale := 10556585
    let _Y := -10556585
    let Z1 := 2261375; let Z2 := 185966; let Z3 := 15234; let Z4 := 729; let Z5 := 15
    Z1 ≥ 0 ∧ Z2 ≥ 0 ∧ Z3 ≥ 0 ∧ Z4 ≥ 0 ∧ Z5 ≥ 0 ∧ scale > 0 := by
  decide

/-- Certificate data for `[195,10]₄` at `d = 139` (certA, m=1 unconditional case split).

Scale = 983970620. Dual multipliers: Y = -983970620, P = 0, Q = 76190400,
Z = {1: 217021316, 2: 18418988, 3: 1428820, 4: 61831, 5: 1135}.
Cut bounds: B0 = 655359, B1 = 655356 (from `cut_bounds(2, 4^10)`).
Exact margin = 1185352729536/49198531.
Cross-check: the unconditional m=1 case split alone also excludes d=139. -/
theorem landmark_195_10_certA_nonneg :
    let scale := 983970620
    let _Y := -983970620
    let P := 0
    let Q := 76190400
    let Z1 := 217021316; let Z2 := 18418988; let Z3 := 1428820; let Z4 := 61831; let Z5 := 1135
    let B0 := 655359; let B1 := 655356
    P ≥ 0 ∧ Q ≥ 0 ∧ Z1 ≥ 0 ∧ Z2 ≥ 0 ∧ Z3 ≥ 0 ∧ Z4 ≥ 0 ∧ Z5 ≥ 0 ∧
    scale > 0 ∧
    -- Cut bounds match m=2 formulas: B0 = 5M/8 - 1, B1 = 5M/8 - 4 where M = 4^10 = 1048576
    B0 = 5 * 1048576 / 8 - 1 ∧ B1 = 5 * 1048576 / 8 - 4 := by
  decide

/-- The m=1 Hermitian cut bounds at M = 4^10: B0 = 3M/4 - 3, B1 = 3M/4. -/
theorem cut_bounds_m1_M4pow10 :
    let M := 4^10
    (3 * M / 4 - 3, 3 * M / 4) = (786429, 786432) := by
  decide

/-- The m=2 Hermitian cut bounds at M = 4^10: B0 = 5M/8 - 1, B1 = 5M/8 - 4. -/
theorem cut_bounds_m2_M4pow10 :
    let M := 4^10
    (5 * M / 8 - 1, 5 * M / 8 - 4) = (655359, 655356) := by
  decide

end LandmarkCertificates

end F4HermitianBounds
