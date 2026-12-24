/-
The diameter in the path bound has to be the diameter of the full mask. Two active blocks joined
by a single observed cell of zero flow have a quotient of diameter 1, yet no constant `C` makes
`‖X - M‖² ≤ C (η/μ + (η/μ)²)` true for all of them: a long path hidden inside one block is lost
by contraction.
-/
import QuotientDichotomy.Chain

namespace QuotientDichotomy
open Lean.Grind

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

/-- Diagonal flow: `1/2` on the isolated pair, `φ` on the path. -/
def diagF (k : Nat) (φ : K) (i : Nat) : K := if i = 2 * k then 1 / 2 else φ

/-- Subdiagonal flow: the last cell, joining the two blocks, carries nothing. -/
def subF (k : Nat) (φ : K) (i : Nat) : K := if i = 2 * k then 0 else φ

/-- A table on the chain mask with `2k + 1` rows. Rows and columns below `2k` form a path with
flow `φ` on every cell, the last row and column form an isolated pair of mass `1/2`. -/
def twoBlock (k : Nat) (φ : K) (i j : Fin (2 * k + 1)) : K :=
  (if j = i then diagF k φ i.val else 0) + (if i.val = j.val + 1 then subF k φ i.val else 0)

theorem twoBlock_diag (k : Nat) (φ : K) (i : Fin (2 * k + 1)) :
    twoBlock k φ i i = diagF k φ i.val := by
  unfold twoBlock; rw [ite_eq_left rfl, ite_eq_right (by omega)]; grind

theorem twoBlock_sub (k : Nat) (φ : K) (i j : Fin (2 * k + 1)) (h : i.val = j.val + 1) :
    twoBlock k φ i j = subF k φ i.val := by
  unfold twoBlock
  rw [ite_eq_right (by intro e; rw [e] at h; omega), ite_eq_left h]; grind

theorem twoBlock_row (k : Nat) (φ : K) (i : Fin (2 * k + 1)) :
    fsum (fun j => twoBlock k φ i j)
      = diagF k φ i.val + if i.val = 0 then 0 else subF k φ i.val := by
  unfold twoBlock
  rw [fsum_add, fsum_pick (fun _ => diagF k φ i.val) i]
  congr 1
  by_cases h : i.val = 0
  · rw [ite_eq_left h, fsum_congr fun j => ite_eq_right (by omega), fsum_zero]
  · rw [ite_eq_right h, fsum_congr fun j : Fin (2 * k + 1) => show
      (if i.val = j.val + 1 then subF k φ i.val else 0)
        = if j = ⟨i.val - 1, by omega⟩ then subF k φ i.val else 0 by
      by_cases e : i.val = j.val + 1
      · rw [ite_eq_left e, ite_eq_left (Fin.ext (by simp; omega))]
      · rw [ite_eq_right e, ite_eq_right (by intro h'; apply e; rw [h']; simp; omega)]]
    exact fsum_pick (fun _ => subF k φ i.val) _

theorem twoBlock_total {k : Nat} (hk : 0 < k) {φ : K} (hφ : (8 * (k : K) - 2) * φ = 1) :
    fsum (fun i => fsum fun j => twoBlock k φ i j) = 1 := by
  rw [fsum_congr fun i => twoBlock_row k φ i]
  have h : ∀ n, n + 1 ≤ 2 * k → (fsum fun i : Fin (n + 1) =>
      diagF k φ i.val + if i.val = 0 then 0 else subF k φ i.val) = (2 * (n : K) + 1) * φ := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [fsum, Fin.val_last, ite_true]
      unfold diagF; rw [ite_eq_right (by omega), cast_zero]; grind
    | succ n ih =>
      intro hn
      have h0 := ih (by omega)
      rw [fsum]
      have e : (fsum fun i : Fin (n + 1) => diagF k φ (i.castSucc).val +
        if (i.castSucc).val = 0 then 0 else subF k φ (i.castSucc).val) = _ := h0
      rw [e, Fin.val_last, ite_eq_right (by omega)]
      unfold diagF subF
      rw [ite_eq_right (by omega), ite_eq_right (by omega), cast_succ]; grind
  have h1 := h (2 * k - 1) (by omega)
  rw [fsum]
  have e : (fsum fun i : Fin (2 * k) => diagF k φ (i.castSucc).val +
      if (i.castSucc).val = 0 then 0 else subF k φ (i.castSucc).val)
      = (2 * ((2 * k - 1 : Nat) : K) + 1) * φ := by
    have key : ∀ n, n = 2 * k - 1 + 1 → (fsum fun i : Fin n => diagF k φ i.val +
      if i.val = 0 then 0 else subF k φ i.val) = (2 * ((2 * k - 1 : Nat) : K) + 1) * φ := by
      intro n hn; subst hn; exact h1
    exact key (2 * k) (by omega)
  have c : ((2 * k - 1 : Nat) : K) + 1 = 2 * k := by
    rw [← cast_succ, show 2 * k - 1 + 1 = k + k by omega, cast_add]; grind
  rw [e, Fin.val_last, ite_eq_right (by omega)]
  unfold diagF subF
  rw [ite_eq_left rfl, ite_eq_left rfl]
  grind

/-- Row and column margins of the two-block table. -/
def rowM (k : Nat) (φ : K) (i : Fin (2 * k + 1)) : K := fsum fun j => twoBlock k φ i j
def colM (k : Nat) (φ : K) (j : Fin (2 * k + 1)) : K := fsum fun i => twoBlock k φ i j

theorem twoBlock_nn {k : Nat} {φ : K} (h0 : 0 < φ) (i j : Fin (2 * k + 1)) :
    0 ≤ twoBlock k φ i j := by
  have := one_pos (K := K)
  unfold twoBlock diagF subF
  repeat' split
  all_goals grind

theorem diagF_ge {k : Nat} {φ : K} (h0 : φ ≤ 1 / 2) (i : Nat) : φ ≤ diagF k φ i := by
  unfold diagF; split <;> grind

theorem twoBlock_transport {k : Nat} (hk : 0 < k) {φ : K} (h0 : 0 < φ) (h2 : φ ≤ 1 / 2)
    (hφ : (8 * (k : K) - 2) * φ = 1) :
    Transport (chainE (2 * k + 1)) (twoBlock k φ) (rowM k φ) (colM k φ) ∧
    (∀ i, φ ≤ rowM k φ i) ∧ ∀ j, φ ≤ colM k φ j := by
  have ha : ∀ i, φ ≤ rowM k φ i := fun i => by
    have h1 := le_fsum (twoBlock_nn h0 i) i
    rw [twoBlock_diag] at h1
    exact Std.le_trans (diagF_ge h2 _) h1
  have hb : ∀ j, φ ≤ colM k φ j := fun j => by
    have h1 := le_fsum (fun i => twoBlock_nn h0 i j) j
    rw [twoBlock_diag] at h1
    exact Std.le_trans (diagF_ge h2 _) h1
  refine ⟨⟨twoBlock_nn h0, ?_, fun _ => rfl, fun _ => rfl, fun i => ?_, fun j => ?_,
    twoBlock_total hk hφ⟩, ha, hb⟩
  · intro i j h
    unfold twoBlock at h
    by_cases e : j = i
    · exact .inl (by rw [e])
    · by_cases e' : i.val = j.val + 1
      · exact .inr e'
      · rw [ite_eq_right e, ite_eq_right e'] at h; grind
  · have := ha i; grind
  · have := hb j; grind

/-- Which of the two blocks a vertex belongs to. -/
def side (k : Nat) : Vtx (2 * k + 1) (2 * k + 1) → Bool
  | .inl i => decide (i.val < 2 * k)
  | .inr j => decide (j.val < 2 * k)

/-- The strongly connected classes of the residual graph are exactly the two sides. -/
theorem twoBlock_classes {k : Nat} (hk : 0 < k) {φ : K} (h0 : 0 < φ) (h2 : φ ≤ 1 / 2)
    (x y : Vtx (2 * k + 1) (2 * k + 1)) :
    (Reach (Res (chainE (2 * k + 1)) (twoBlock k φ)) x y ∧
      Reach (Res (chainE (2 * k + 1)) (twoBlock k φ)) y x) ↔ side k x = side k y := by
  let R := Res (chainE (2 * k + 1)) (twoBlock k φ)
  have tr : ∀ {u v w}, Reach R u v → Reach R v w → Reach R u w :=
    fun ⟨m, h⟩ ⟨n, g⟩ => ⟨m + n, h.append g⟩
  have one : ∀ {u v}, R u v → Reach R u v := fun r => ⟨1, .snoc (.nil _) r⟩
  have dg : ∀ i : Fin (2 * k + 1), R (.inl i) (.inr i) ∧ R (.inr i) (.inl i) := by
    intro i
    refine ⟨.inl rfl, ?_⟩
    show 0 < twoBlock k φ i i
    rw [twoBlock_diag]; have := diagF_ge (k := k) h2 i.val; grind
  constructor
  · -- the path block cannot be left
    rintro ⟨h1, h3⟩
    have closed : ∀ u v, R u v → side k u = true → side k v = true := by
      intro u v r hu
      match u, v, r with
      | .inl i, .inr j, r =>
        simp only [side, decide_eq_true_eq] at hu ⊢
        rcases (show chainE _ i j from r) with h | h <;> omega
      | .inr j, .inl i, r =>
        simp only [side, decide_eq_true_eq] at hu ⊢
        have hr : 0 < twoBlock k φ i j := r
        apply Classical.byContradiction
        intro hi
        have hi2 : i.val = 2 * k := by omega
        by_cases e' : i.val = j.val + 1
        · rw [twoBlock_sub k φ i j e'] at hr
          unfold subF at hr; rw [ite_eq_left hi2] at hr; grind
        · unfold twoBlock at hr
          rw [ite_eq_right (by intro e; rw [e] at hu; omega), ite_eq_right e'] at hr; grind
    obtain ⟨n1, p1⟩ := h1
    obtain ⟨n2, p2⟩ := h3
    cases hx : side k x <;> cases hy : side k y
    · rfl
    · have := p2.closed closed hy; rw [hx] at this; cases this
    · have := p1.closed closed hx; rw [hy] at this; cases this
    · rfl
  · -- inside a side everything is joined both ways
    have path : ∀ n (hn : n < 2 * k), Reach R (.inl ⟨0, by omega⟩) (.inl ⟨n, by omega⟩) ∧
        Reach R (.inl ⟨n, by omega⟩) (.inl ⟨0, by omega⟩) := by
      intro n
      induction n with
      | zero => intro _; exact ⟨⟨0, .nil _⟩, ⟨0, .nil _⟩⟩
      | succ n ih =>
        intro hn
        obtain ⟨g1, g2⟩ := ih (by omega)
        have d := dg ⟨n, by omega⟩
        have s1 : R (.inl ⟨n + 1, by omega⟩) (.inr ⟨n, by omega⟩) := .inr rfl
        have s2 : R (.inr ⟨n, by omega⟩) (.inl ⟨n + 1, by omega⟩) := by
          show 0 < twoBlock k φ _ _
          rw [twoBlock_sub k φ _ _ rfl]
          unfold subF; rw [ite_eq_right (by simp; omega)]; exact h0
        exact ⟨tr g1 (tr (one d.1) (one s2)), tr (one s1) (tr (one d.2) g2)⟩
    have base : ∀ v, side k v = true → Reach R (.inl ⟨0, by omega⟩) v ∧
        Reach R v (.inl ⟨0, by omega⟩) := by
      intro v hv
      cases v with
      | inl i => simp only [side, decide_eq_true_eq] at hv; exact path i.val hv
      | inr j =>
        simp only [side, decide_eq_true_eq] at hv
        obtain ⟨g1, g2⟩ := path j.val hv
        exact ⟨tr g1 (one (dg j).1), tr (one (dg j).2) g2⟩
    have last : ∀ v, side k v = false → Reach R (.inl (Fin.last _)) v ∧
        Reach R v (.inl (Fin.last _)) := by
      intro v hv
      cases v with
      | inl i =>
        simp only [side, decide_eq_false_iff_not] at hv
        have : i = Fin.last _ := Fin.ext (by simp; omega)
        subst this; exact ⟨⟨0, .nil _⟩, ⟨0, .nil _⟩⟩
      | inr j =>
        simp only [side, decide_eq_false_iff_not] at hv
        have : j = Fin.last _ := Fin.ext (by simp; omega)
        subst this; exact ⟨one (dg _).1, one (dg _).2⟩
    intro h
    cases hx : side k x with
    | true =>
      have a := base x hx; have b := base y (by rw [← h]; exact hx)
      exact ⟨tr a.2 b.1, tr b.2 a.1⟩
    | false =>
      have a := last x hx; have b := last y (by rw [← h]; exact hx)
      exact ⟨tr a.2 b.1, tr b.2 a.1⟩

/-! ### A competitor turning by a small angle at every step -/

/-- Unit row vectors at angle `2 i θ`, `tan θ = T`. -/
def turnP (n : Nat) (T : K) (i : Fin n) : Fin 2 → K :=
  pair ((cpow T (2 * i.val)).1 * ((1 + T * T) ^ i.val)⁻¹)
    ((cpow T (2 * i.val)).2 * ((1 + T * T) ^ i.val)⁻¹)

/-- Column vectors of squared length `1 + T²` at angle `(2 j + 1) θ`. -/
def turnQ (n : Nat) (T : K) (j : Fin n) : Fin 2 → K :=
  pair ((cpow T (2 * j.val + 1)).1 * ((1 + T * T) ^ j.val)⁻¹)
    ((cpow T (2 * j.val + 1)).2 * ((1 + T * T) ^ j.val)⁻¹)

theorem turn_dot (n : Nat) (T : K) (i j : Fin n) :
    (1 + T * T) ^ i.val * (1 + T * T) ^ j.val * dot (turnP n T i) (turnQ n T j)
      = cdot T (2 * i.val) (2 * j.val + 1) := by
  have h1 := gpos T i.val
  have h2 := gpos T j.val
  have e1 : (1 + T * T) ^ i.val * ((1 + T * T) ^ i.val)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have e2 : (1 + T * T) ^ j.val * ((1 + T * T) ^ j.val)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  unfold turnP turnQ cdot; rw [dot_pair]
  generalize (1 + T * T) ^ i.val = X at *
  generalize (1 + T * T) ^ j.val = Y at *
  generalize X⁻¹ = X' at *
  generalize Y⁻¹ = Y' at *
  grind

theorem turn_entry (n : Nat) (T : K) (i j : Fin n) (l : Nat)
    (h : i.val = j.val + 1 + l ∨ j.val = i.val + l) :
    (1 + T * T) ^ l * dot (turnP n T i) (turnQ n T j) = (cpow T (2 * l + 1)).1 := by
  have h0 := turn_dot n T i j
  rcases h with h | h
  · have hp := gpos T (2 * j.val + 1)
    rw [h, show 2 * (j.val + 1 + l) = 2 * j.val + 1 + (2 * l + 1) by omega, cdot_shift] at h0
    apply Classical.byContradiction
    intro hne
    apply hne
    have e : (1 + T * T) ^ (j.val + 1 + l) * (1 + T * T) ^ j.val
        = (1 + T * T) ^ (2 * j.val + 1) * (1 + T * T) ^ l := by
      rw [← pow_add', ← pow_add']; congr 1; omega
    rw [e] at h0
    generalize (1 + T * T) ^ (2 * j.val + 1) = X at *
    generalize (1 + T * T) ^ l = Y at *
    grind
  · have hp := gpos T (2 * i.val)
    rw [h, show 2 * (i.val + l) + 1 = 2 * i.val + (2 * l + 1) by omega, cdot_comm, cdot_shift] at h0
    have e : (1 + T * T) ^ i.val * (1 + T * T) ^ (i.val + l)
        = (1 + T * T) ^ (2 * i.val) * (1 + T * T) ^ l := by
      rw [← pow_add', ← pow_add']; congr 1; omega
    rw [e] at h0
    generalize (1 + T * T) ^ (2 * i.val) = X at *
    generalize (1 + T * T) ^ l = Y at *
    grind

theorem turn_fits (n : Nat) (T : K) : Fits (chainE n) (turnP n T) (turnQ n T) := by
  intro i j h
  have := turn_entry n T i j 0 (by rcases h with h | h <;> omega)
  rw [pow_zero'] at this
  simp only [cpow] at this
  grind

theorem turn_nsq (n : Nat) (T : K) (i : Fin n) :
    nsq (turnP n T i) = 1 ∧ nsq (turnQ n T i) = 1 + T * T := by
  have h1 := gpos T i.val
  have e1 : (1 + T * T) ^ i.val * ((1 + T * T) ^ i.val)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have c1 := cdot_shift T (2 * i.val) 0
  have c2 := cdot_shift T (2 * i.val + 1) 0
  simp only [Nat.add_zero, cpow] at c1
  rw [show 2 * i.val = i.val + i.val by omega, pow_add'] at c1
  rw [Nat.add_zero, pow_succ', show 2 * i.val = i.val + i.val by omega, pow_add'] at c2
  simp only [show (cpow T 0).1 = 1 from rfl] at c2
  unfold cdot at c1 c2
  constructor
  · unfold nsq turnP; rw [dot_pair, show 2 * i.val = i.val + i.val by omega]
    generalize (1 + T * T) ^ i.val = X at *
    generalize X⁻¹ = X' at *
    grind
  · unfold nsq turnQ; rw [dot_pair, show 2 * i.val = i.val + i.val by omega]
    generalize (1 + T * T) ^ i.val = X at *
    generalize X⁻¹ = X' at *
    generalize cpow T (i.val + i.val + 1) = c at *
    grind

theorem fsum_below (k n : Nat) (c : K) :
    (fsum fun j : Fin n => if j.val < k then c else 0) = if n ≤ k then n * c else k * c := by
  induction n with
  | zero => simp only [fsum, Nat.zero_le, ite_true]; rw [cast_zero]; grind
  | succ n ih =>
    simp only [fsum]
    have e : (fsum fun j : Fin n => if (j.castSucc).val < k then c else 0) = _ := ih
    rw [e, Fin.val_last]
    rcases Nat.lt_trichotomy n k with h | h | h
    · rw [ite_eq_left (by omega : n ≤ k), ite_eq_left h, ite_eq_left (by omega : n + 1 ≤ k),
        cast_succ]; grind
    · subst h
      rw [ite_eq_left (Nat.le_refl _), ite_eq_right (by omega), ite_eq_right (by omega)]; grind
    · rw [ite_eq_right (by omega : ¬ n ≤ k), ite_eq_right (by omega),
        ite_eq_right (by omega : ¬ n + 1 ≤ k)]; grind

/-- **The quotient diameter does not control the error.** For every natural `C` there is a
connected mask whose residual graph has exactly two strongly connected classes (so the weak
quotient has two vertices and diameter 1), with margins at least `μ`, and an agreeing competitor
with `‖X - M‖² > C (η/μ + (η/μ)²)`. -/
theorem quotient_diameter_fails (K : Type) [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
    [Std.IsLinearOrder K] [OrderedRing K] (C : Nat) :
    ∃ (n : Nat) (E : Fin n → Fin n → Prop) (F : Fin n → Fin n → K) (a b : Fin n → K) (μ : K)
      (P Q : Fin n → Fin 2 → K) (cls : Vtx n n → Bool),
      Transport E F a b ∧ AllReach (Adj E) ∧
      (∀ x y, (Reach (Res E F) x y ∧ Reach (Res E F) y x) ↔ cls x = cls y) ∧
      (∃ x, cls x = true) ∧ (∃ x, cls x = false) ∧
      0 < μ ∧ (∀ i, μ ≤ a i) ∧ (∀ j, μ ≤ b j) ∧ Fits E P Q ∧
      (C : K) * (gap a b P Q / μ + gap a b P Q / μ * (gap a b P Q / μ)) < err a b P Q := by
  have h01 := one_pos (K := K)
  obtain ⟨k, hkC⟩ : ∃ k, k = 2592 * C + 1 := ⟨_, rfl⟩
  have hk : 0 < k := by omega
  have hk1 : (1 : K) ≤ k := by
    have := cast_le (K := K) (show 1 ≤ k from hk)
    rwa [show (1 : Nat) = 0 + 1 from rfl, cast_succ, cast_zero,
      show (0 : K) + 1 = 1 by grind] at this
  have h8 : 0 < 8 * (k : K) - 2 := by grind
  have h0 := inv_pos' h8
  have hφ : (8 * (k : K) - 2) * (8 * (k : K) - 2)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  generalize (8 * (k : K) - 2)⁻¹ = φ at h0 hφ
  have h2 : φ ≤ 1 / 2 := by
    apply le_of_mul_le h8; rw [hφ]; grind
  have h4 : 0 < 4 * (k : K) + 1 := by grind
  have hT := inv_pos' h4
  have hTe : (4 * (k : K) + 1) * (4 * (k : K) + 1)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  generalize (4 * (k : K) + 1)⁻¹ = T at hT hTe
  obtain ⟨tr, ha, hb⟩ := twoBlock_transport hk h0 h2 hφ
  refine ⟨2 * k + 1, chainE _, twoBlock k φ, rowM k φ, colM k φ, φ, turnP _ T, turnQ _ T, side k,
    tr, chain_connected, twoBlock_classes hk h0 h2, ⟨.inl ⟨0, by omega⟩, by simp [side]; omega⟩,
    ⟨.inl (Fin.last _), by simp [side]⟩, h0, ha, hb, turn_fits _ T, ?_⟩
  -- the excess is `T² / 2` whatever the margins are
  have hgap : gap (rowM k φ) (colM k φ) (turnP _ T) (turnQ _ T) = T * T / 2 := by
    have e1 : (fsum fun i => rowM k φ i * nsq (turnP (2 * k + 1) T i)) = 1 := by
      rw [← tr.total]; exact fsum_congr fun i => by rw [(turn_nsq _ T i).1]; grind
    have e2 : (fsum fun j => colM k φ j * nsq (turnQ (2 * k + 1) T j)) = 1 + T * T := by
      rw [fsum_congr fun j => show colM k φ j * nsq (turnQ (2 * k + 1) T j)
        = (1 + T * T) * colM k φ j by rw [(turn_nsq _ T j).2]; grind, fsum_mul, tr.total_col]
      grind
    unfold gap; rw [e1, e2]; grind
  -- entries of the last row in the first `k` columns are off by at least `1/18`
  have hcell : ∀ j : Fin (2 * k + 1), j.val < k →
      1 / 18 ≤ 1 - dot (turnP (2 * k + 1) T (Fin.last (2 * k))) (turnQ (2 * k + 1) T j) := by
    intro j hj
    have e := turn_entry _ T (Fin.last (2 * k)) j (2 * k - 1 - j.val) (.inl (by simp; omega))
    obtain ⟨l, hl⟩ : ∃ l, 2 * k - 1 - j.val = l := ⟨_, rfl⟩
    rw [hl] at e
    have hlk : k ≤ l := by omega
    have hl2 : l < 2 * k := by omega
    have c1 := cast_le (K := K) hlk
    have c2 : (l : K) + 1 ≤ 2 * k := by
      have := cast_le (K := K) (show l + 1 ≤ k + k by omega)
      rw [cast_succ, cast_add] at this; grind
    have cK : ((2 * l + 1 : Nat) : K) = 2 * l + 1 := by
      rw [show 2 * l + 1 = l + l + 1 by omega, cast_succ, cast_add]; grind
    have hKT : ((2 * l + 1 : Nat) : K) * T ≤ 1 := by
      rw [cK]
      have := mul_le_mul_l (Std.le_of_lt hT) (show 2 * (l : K) + 1 ≤ 4 * k + 1 by grind)
      grind
    obtain ⟨_, _, b3, b4⟩ := cpow_bounds (Std.le_of_lt hT) hKT
    have b5 := kk_nn T (2 * l + 1)
    have b6 := sq_le_of_abs hKT (by
      have := mul_nn (cast_nn (K := K) (2 * l + 1)) (Std.le_of_lt hT); grind)
    have b7 := mul_nn (cast_nn (K := K) (2 * l + 1)) (sq_nn T)
    have re0 : 0 ≤ (cpow T (2 * l + 1)).1 := by grind
    have hg := gpos T l
    have hg1 : 1 ≤ (1 + T * T) ^ l := by
      have := pow_mono (a := (1 : K)) (b := 1 + T * T) (by grind) (by have := sq_nn T; grind) l
      have e1 : ∀ n : Nat, (1 : K) ^ n = 1 := by
        intro n; induction n with
        | zero => exact pow_zero' 1
        | succ n ih => rw [pow_succ', ih]; grind
      rwa [e1] at this
    have hd0 : 0 ≤ dot (turnP (2 * k + 1) T (Fin.last (2 * k))) (turnQ (2 * k + 1) T j) := by
      apply le_of_mul_le hg; grind
    have hd1 := mul_le_mul_l hd0 hg1
    -- compare with `k`
    rw [cK] at b3
    have q1 : 4 * ((k : K) * k) + 2 * k ≤ (2 * l + 1) * (2 * l + 1) - (2 * l + 1) := by
      have := sq_le_of_abs c1 (by grind); grind
    have q2 := mul_le_mul_l (sq_nn T) q1
    have q3 : 4 * (((4 * (k : K) + 1) * T) * ((4 * (k : K) + 1) * T))
        ≤ 18 * ((T * T) * (4 * ((k : K) * k) + 2 * k)) := by
      have r1 : 4 * ((4 * (k : K) + 1) * (4 * (k : K) + 1)) ≤ 18 * (4 * ((k : K) * k) + 2 * k) := by
        have := mul_nn (show 0 ≤ (k : K) - 1 by grind) (show 0 ≤ (k : K) by grind); grind
      have := mul_le_mul_l (sq_nn T) r1
      grind
    rw [hTe] at q3
    grind
  -- so the squared error is at least `1 / 5184`
  have herr : 1 / 5184 ≤ err (rowM k φ) (colM k φ) (turnP (2 * k + 1) T) (turnQ (2 * k + 1) T) := by
    have hrow := tr.row_pos
    have hcol := tr.col_pos
    have hlast : 1 / 2 ≤ rowM k φ (Fin.last (2 * k)) := by
      have h1 := le_fsum (twoBlock_nn h0 (Fin.last (2 * k))) (Fin.last (2 * k))
      rw [twoBlock_diag] at h1
      simp only [diagF, Fin.val_last, ite_true] at h1
      exact h1
    have s1 := le_fsum (f := fun i => fsum fun j => rowM k φ i * colM k φ j *
        ((dot (turnP (2 * k + 1) T i) (turnQ (2 * k + 1) T j) - 1) * (dot (turnP (2 * k + 1) T i) (turnQ (2 * k + 1) T j) - 1)))
      (fun i => fsum_nn fun j => mul_nn (mul_nn (Std.le_of_lt (hrow i)) (Std.le_of_lt (hcol j)))
        (sq_nn _)) (Fin.last (2 * k))
    have s2 : (fsum fun j : Fin (2 * k + 1) => if j.val < k then φ / 648 else 0) ≤
        fsum fun j => rowM k φ (Fin.last (2 * k)) * colM k φ j *
        ((dot (turnP (2 * k + 1) T (Fin.last (2 * k))) (turnQ (2 * k + 1) T j) - 1) *
          (dot (turnP (2 * k + 1) T (Fin.last (2 * k))) (turnQ (2 * k + 1) T j) - 1)) := by
      refine fsum_mono fun j => ?_
      split
      · rename_i hj
        have t1 := hcell j hj
        have t2 := sq_le_of_abs t1 (by grind)
        have t3 := mul_le_mul_l (Std.le_of_lt h0) hlast
        have t4 := mul_le_mul_l (Std.le_of_lt (hrow (Fin.last (2 * k)))) (hb j)
        have t5 := mul_le_mul_l (mul_nn (Std.le_of_lt (hrow (Fin.last (2 * k))))
          (Std.le_of_lt (hcol j))) t2
        grind
      · exact mul_nn (mul_nn (Std.le_of_lt (hrow _)) (Std.le_of_lt (hcol j))) (sq_nn _)
    rw [fsum_below, ite_eq_right (by omega)] at s2
    have s3 : 1 / 5184 ≤ (k : K) * (φ / 648) := by grind
    exact Std.le_trans s3 (Std.le_trans s2 s1)
  have hz : gap (rowM k φ) (colM k φ) (turnP (2 * k + 1) T) (turnQ (2 * k + 1) T) / φ ≤ T ∧
      0 ≤ gap (rowM k φ) (colM k φ) (turnP (2 * k + 1) T) (turnQ (2 * k + 1) T) / φ := by
    rw [hgap]
    refine ⟨?_, div_nn (by have := sq_nn T; grind) h0⟩
    have e : T * T / 2 / φ = (4 * (k : K) - 1) * (T * T) := by grind
    rw [e]
    have := sq_nn T
    have e2 : (4 * (k : K) + 1) * (T * T) = T := by grind
    grind
  obtain ⟨z1, z2⟩ := hz
  generalize gap (rowM k φ) (colM k φ) (turnP (2 * k + 1) T) (turnQ (2 * k + 1) T) / φ = z at z1 z2 ⊢
  have hT1 : T ≤ 1 := by
    apply le_of_mul_le h4; rw [hTe]; grind
  have z3 := sq_le_of_abs z1 (by grind)
  have z4 := mul_le_mul_l (Std.le_of_lt hT) hT1
  have z5 := mul_le_mul_l (cast_nn (K := K) C) (show z + z * z ≤ 2 * T by grind)
  have hC : (k : K) = 2592 * C + 1 := by
    have e : ∀ n : Nat, ((2592 * n : Nat) : K) = 2592 * n := by
      intro n; rw [cast_mul, ← Semiring.ofNat_eq_natCast 2592]
    rw [hkC, cast_succ, e]
  have z6 : (C : K) * (2 * T) < 1 / 5184 := by
    have := mul_pos' hT (show (0 : K) < 5 by grind)
    rw [hC] at hTe
    grind
  grind

end
end QuotientDichotomy
