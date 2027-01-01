/-!
# Online two-mode controllers, their cost and their worst-case ratio

Time is measured in ticks, with `q` ticks in one unit step. A safe step takes `q` ticks and
gives one unit of progress. A fast step takes `q + over` ticks. The adversary picks an outcome
`a`, and the step gives `min a width + 1` units of progress.
-/

namespace DeficitCredit

theorem div_le_iff_le_mul {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  rw [← Rat.not_lt, Rat.lt_div_iff hc, Rat.not_lt]

theorem le_div_iff_mul_le {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← Rat.not_lt, Rat.div_lt_iff hc, Rat.not_lt]

theorem scale_ratio {q : Rat} (hq : 0 < q) (l p c : Rat) :
    ((1 + l / q) * p + c / q) * q = (q + l) * p + c := by
  have : q ≠ 0 := by grind
  grind

/-- What a controller does in one step. -/
inductive Mode where
  | safe
  | fast (over width : Nat)

/-- Ticks spent beyond a safe step. -/
def Mode.over : Mode → Nat
  | .safe => 0
  | .fast o _ => o

/-- Units of progress on outcome `a`. -/
def Mode.gain : Mode → Nat → Nat
  | .safe, _ => 1
  | .fast _ width, a => min a width + 1

/-- An online controller. The mode depends on the state alone, so it is fixed before the outcome
is seen. The state type is arbitrary and may be infinite. -/
structure Machine (σ : Type u) where
  start : σ
  mode : σ → Mode
  next : σ → Nat → σ

namespace Machine

variable {σ : Type u} (M : Machine σ)

/-- State reached from `s` on the outcomes `w`. -/
def run (s : σ) (w : List Nat) : σ := w.foldl M.next s

/-- Ticks spent from `s` on the outcomes `w`. -/
def ticks (q : Nat) : σ → List Nat → Nat
  | _, [] => 0
  | s, a :: w => q + (M.mode s).over + ticks q (M.next s a) w

/-- Progress made from `s` on the outcomes `w`. -/
def progress : σ → List Nat → Nat
  | _, [] => 0
  | s, a :: w => (M.mode s).gain a + progress (M.next s a) w

/-- Cost in unit steps. -/
def cost (q : Nat) (s : σ) (w : List Nat) : Rat := (M.ticks q s w : Rat) / q

/-- `rho` bounds the cost per unit of progress on every word, up to a fixed constant. -/
def Guarantees (q : Nat) (rho : Rat) : Prop :=
  ∃ C : Rat, ∀ w, M.cost q M.start w ≤ rho * M.progress M.start w + C

/-- `rho` is the exact worst-case ratio: it is guaranteed, and nothing smaller is. -/
def WorstRatio (q : Nat) (rho : Rat) : Prop :=
  M.Guarantees q rho ∧ ∀ r, M.Guarantees q r → rho ≤ r

/-- Reduced cost in ticks: ticks spent, minus `q + lam` for each unit of progress. -/
def reduced (q : Nat) (lam : Rat) (s : σ) (w : List Nat) : Rat :=
  (M.ticks q s w : Rat) - (q + lam) * M.progress s w

/-- Reduced cost of a single step. -/
def stepReduced (q : Nat) (lam : Rat) (s : σ) (a : Nat) : Rat :=
  ((q + (M.mode s).over : Nat) : Rat) - (q + lam) * (M.mode s).gain a

@[simp] theorem run_nil (s : σ) : M.run s [] = s := rfl

@[simp] theorem run_cons (s : σ) (a : Nat) (w : List Nat) :
    M.run s (a :: w) = M.run (M.next s a) w := rfl

theorem run_append (s : σ) (u w : List Nat) : M.run s (u ++ w) = M.run (M.run s u) w := by
  simp [run, List.foldl_append]

theorem ticks_append (q : Nat) (s : σ) (u w : List Nat) :
    M.ticks q s (u ++ w) = M.ticks q s u + M.ticks q (M.run s u) w := by
  induction u generalizing s with
  | nil => simp [ticks]
  | cons a u ih => simp [ticks, ih, Nat.add_assoc]

theorem progress_append (s : σ) (u w : List Nat) :
    M.progress s (u ++ w) = M.progress s u + M.progress (M.run s u) w := by
  induction u generalizing s with
  | nil => simp [progress]
  | cons a u ih => simp [progress, ih, Nat.add_assoc]

@[simp] theorem reduced_nil (q : Nat) (lam : Rat) (s : σ) : M.reduced q lam s [] = 0 := by
  simp [reduced, ticks, progress]
  grind

theorem reduced_cons (q : Nat) (lam : Rat) (s : σ) (a : Nat) (w : List Nat) :
    M.reduced q lam s (a :: w) = M.stepReduced q lam s a + M.reduced q lam (M.next s a) w := by
  simp only [reduced, stepReduced, ticks, progress, Rat.natCast_add]
  grind

theorem reduced_append (q : Nat) (lam : Rat) (s : σ) (u w : List Nat) :
    M.reduced q lam s (u ++ w) = M.reduced q lam s u + M.reduced q lam (M.run s u) w := by
  simp only [reduced, ticks_append, progress_append, Rat.natCast_add]
  grind

/-- Repeat a word `n` times. -/
def pow (c : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => c ++ pow c n

theorem run_pow {s : σ} {c : List Nat} (h : M.run s c = s) (n : Nat) : M.run s (pow c n) = s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow, run_append, h, ih]

theorem reduced_pow (q : Nat) (lam : Rat) {s : σ} {c : List Nat} (h : M.run s c = s) (n : Nat) :
    M.reduced q lam s (pow c n) = n * M.reduced q lam s c := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow, reduced_append, h, ih, Rat.natCast_add]; grind

theorem guarantees_iff {q : Nat} (hq : 0 < q) (lam : Rat) :
    M.Guarantees q (1 + lam / q) ↔ ∃ C : Rat, ∀ w, M.reduced q lam M.start w ≤ C := by
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  constructor
  · rintro ⟨C, h⟩
    refine ⟨C * q, fun w => ?_⟩
    have h1 := h w
    have h2 := scale_ratio hq' lam (M.progress M.start w) (C * q)
    rw [Rat.mul_div_cancel (by grind)] at h2
    rw [cost, div_le_iff_le_mul hq', h2] at h1
    unfold reduced
    grind
  · rintro ⟨C, h⟩
    refine ⟨C / q, fun w => ?_⟩
    have := h w
    rw [cost, div_le_iff_le_mul hq', scale_ratio hq']
    unfold reduced at this
    grind

/-- Zero reduced cost means the cost is exactly `1 + lam / q` times the progress. -/
theorem cost_eq_of_reduced_zero {q : Nat} (hq : 0 < q) {lam : Rat} {s : σ} {w : List Nat}
    (h : M.reduced q lam s w = 0) : M.cost q s w = (1 + lam / q) * M.progress s w := by
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  have h1 := scale_ratio hq' lam (M.progress s w) 0
  have h2 : (M.ticks q s w : Rat) = ((1 + lam / q) * M.progress s w) * q := by
    unfold reduced at h
    grind
  rw [cost, h2, Rat.mul_div_cancel (by grind)]

/-- Every ratio has the form `1 + lam / q`. -/
theorem ratio_form {q : Nat} (hq : 0 < q) (r : Rat) : r = 1 + (q * (r - 1)) / q := by
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  grind

theorem ratio_mono {q : Nat} (hq : 0 < q) {x y : Rat} (h : x ≤ y) :
    1 + x / q ≤ 1 + y / q := by
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  have := (div_le_iff_le_mul (a := x) (b := y / q) hq').2 (by
    rw [Rat.div_mul_cancel (by grind)]; exact h)
  grind

variable {M} in
theorem Guarantees.mono {q : Nat} {r r' : Rat} (h : M.Guarantees q r) (hr : r ≤ r') :
    M.Guarantees q r' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun w => ?_⟩
  have h1 := Rat.mul_le_mul_of_nonneg_right hr (Rat.natCast_nonneg (a := M.progress M.start w))
  have h2 := hC w
  grind

/-- To show that a ratio is least, it is enough to compare rates in ticks. -/
theorem worstRatio_of {q : Nat} (hq : 0 < q) {x : Rat} (h : M.Guarantees q (1 + x / q))
    (hl : ∀ lam, M.Guarantees q (1 + lam / q) → x ≤ lam) : M.WorstRatio q (1 + x / q) := by
  refine ⟨h, fun r hr => ?_⟩
  rw [ratio_form hq r] at hr ⊢
  exact ratio_mono hq (hl _ hr)

/-- A number whose multiples stay bounded is not positive. -/
theorem nonpos_of_mul_le {x K : Rat} (h : ∀ n : Nat, n * x ≤ K) : x ≤ 0 := by
  by_cases hx : x ≤ 0
  · exact hx
  · by_cases h0 : x = 0
    · grind
    · have hx' : 0 < x := by grind
      have h1 := h ((K / x).ceil.toNat + 1)
      have h2 : K / x ≤ ((K / x).ceil.toNat : Rat) := by
        have h3 : ((K / x).ceil : Rat) ≤ (((K / x).ceil.toNat : Int) : Rat) :=
          Rat.intCast_le_intCast.2 (Int.self_le_toNat _)
        exact Rat.le_trans Rat.le_ceil h3
      rw [div_le_iff_le_mul hx'] at h2
      rw [Rat.natCast_add] at h1
      grind

/-- Going round a loop for ever: a guaranteed ratio makes every reachable loop nonpositive. -/
theorem loop_nonpos {q : Nat} (hq : 0 < q) {lam : Rat} (h : M.Guarantees q (1 + lam / q))
    {s : σ} (u : List Nat) (hu : M.run M.start u = s) {c : List Nat} (hc : M.run s c = s) :
    M.reduced q lam s c ≤ 0 := by
  obtain ⟨C, h⟩ := (M.guarantees_iff hq lam).1 h
  refine nonpos_of_mul_le (K := C - M.reduced q lam M.start u) fun n => ?_
  have := h (u ++ pow c n)
  rw [reduced_append, hu, reduced_pow _ _ _ hc] at this
  grind

/-- A potential on an invariant set of states: no step raises the reduced cost by more than
the potential rises. -/
structure Potential (q : Nat) (lam : Rat) (Inv : σ → Prop) (phi : σ → Rat) : Prop where
  closed : ∀ s a, Inv s → Inv (M.next s a)
  step : ∀ s a, Inv s → M.stepReduced q lam s a ≤ phi (M.next s a) - phi s

variable {M}

theorem Potential.run_inv {q : Nat} {lam : Rat} {Inv : σ → Prop} {phi : σ → Rat}
    (h : M.Potential q lam Inv phi) {s : σ} (hs : Inv s) (w : List Nat) : Inv (M.run s w) := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih (h.closed s a hs)

/-- Steps add up: the reduced cost of a word is at most the rise of the potential. -/
theorem Potential.reduced_le {q : Nat} {lam : Rat} {Inv : σ → Prop} {phi : σ → Rat}
    (h : M.Potential q lam Inv phi) {s : σ} (hs : Inv s) (w : List Nat) :
    M.reduced q lam s w ≤ phi (M.run s w) - phi s := by
  induction w generalizing s with
  | nil => simp; grind
  | cons a w ih =>
    have h1 := ih (h.closed s a hs)
    have h2 := h.step s a hs
    rw [reduced_cons, run_cons]
    grind

/-- A bounded potential gives an explicit bound for every word. -/
theorem Potential.cost_le {q : Nat} (hq : 0 < q) {lam : Rat} {Inv : σ → Prop} {phi : σ → Rat}
    (h : M.Potential q lam Inv phi) (hs : Inv M.start) {B : Rat} (hB : ∀ s, Inv s → phi s ≤ B)
    (w : List Nat) :
    M.cost q M.start w ≤ (1 + lam / q) * M.progress M.start w + (B - phi M.start) / q := by
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  have h1 := h.reduced_le hs w
  have h2 := hB _ (h.run_inv hs w)
  rw [cost, div_le_iff_le_mul hq', scale_ratio hq']
  unfold reduced at h1
  grind

end Machine
end DeficitCredit
