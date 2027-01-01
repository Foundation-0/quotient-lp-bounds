import ScaledCreditCoupling.FinSum

/-!
# Games with costs and gains, and their worst-case ratio

Cost is counted in ticks, with `q` ticks in one unit. A move in a state costs `q + over` ticks and
gains some units. The player and the adversary together pick the moves. A ratio is guaranteed when
the cost of every finite sequence of legal moves is at most that ratio times the gain, up to one
fixed constant.
-/

namespace ScaledCreditCoupling

/-- States, legal moves, the ticks spent beyond `q`, the units gained and the next state. -/
structure Game (σ : Type u) (μ : Type v) where
  start : σ
  legal : σ → μ → Prop
  over : σ → μ → Nat
  gain : σ → μ → Nat
  next : σ → μ → σ

namespace Game

variable {σ : Type u} {μ : Type v} (G : Game σ μ)

/-- Every move of `w` is legal when it is made. -/
def Path : σ → List μ → Prop
  | _, [] => True
  | s, a :: w => G.legal s a ∧ Path (G.next s a) w

/-- The state reached from `s`. -/
def run (s : σ) (w : List μ) : σ := w.foldl G.next s

/-- Ticks spent from `s`. -/
def ticks (q : Nat) : σ → List μ → Nat
  | _, [] => 0
  | s, a :: w => q + G.over s a + ticks q (G.next s a) w

/-- Units gained from `s`. -/
def gains : σ → List μ → Nat
  | _, [] => 0
  | s, a :: w => G.gain s a + gains (G.next s a) w

/-- Cost in units. -/
def cost (q : Nat) (s : σ) (w : List μ) : Rat := (G.ticks q s w : Rat) / q

/-- `rho` bounds the cost per unit gained on every legal sequence, up to a fixed constant. -/
def Guarantees (q : Nat) (rho : Rat) : Prop :=
  ∃ C : Rat, ∀ w, G.Path G.start w → G.cost q G.start w ≤ rho * G.gains G.start w + C

/-- `rho` is guaranteed and nothing smaller is. -/
def WorstRatio (q : Nat) (rho : Rat) : Prop :=
  G.Guarantees q rho ∧ ∀ r, G.Guarantees q r → rho ≤ r

/-- Ticks spent, minus `q + lam` for each unit gained. -/
def reduced (q : Nat) (lam : Rat) (s : σ) (w : List μ) : Rat :=
  (G.ticks q s w : Rat) - (q + lam) * G.gains s w

/-- Reduced cost of one move. -/
def stepReduced (q : Nat) (lam : Rat) (s : σ) (a : μ) : Rat :=
  (q : Rat) + G.over s a - (q + lam) * G.gain s a

@[simp] theorem run_nil (s : σ) : G.run s [] = s := rfl

@[simp] theorem run_cons (s : σ) (a : μ) (w : List μ) :
    G.run s (a :: w) = G.run (G.next s a) w := rfl

theorem run_append (s : σ) (u w : List μ) : G.run s (u ++ w) = G.run (G.run s u) w := by
  simp [run, List.foldl_append]

theorem path_append (s : σ) (u w : List μ) :
    G.Path s (u ++ w) ↔ G.Path s u ∧ G.Path (G.run s u) w := by
  induction u generalizing s with
  | nil => simp [Path]
  | cons a u ih => simp [Path, ih, and_assoc]

theorem ticks_append (q : Nat) (s : σ) (u w : List μ) :
    G.ticks q s (u ++ w) = G.ticks q s u + G.ticks q (G.run s u) w := by
  induction u generalizing s with
  | nil => simp [ticks]
  | cons a u ih => simp [ticks, ih, Nat.add_assoc]

theorem gains_append (s : σ) (u w : List μ) :
    G.gains s (u ++ w) = G.gains s u + G.gains (G.run s u) w := by
  induction u generalizing s with
  | nil => simp [gains]
  | cons a u ih => simp [gains, ih, Nat.add_assoc]

@[simp] theorem reduced_nil (q : Nat) (lam : Rat) (s : σ) : G.reduced q lam s [] = 0 := by
  simp [reduced, ticks, gains]
  grind

theorem reduced_cons (q : Nat) (lam : Rat) (s : σ) (a : μ) (w : List μ) :
    G.reduced q lam s (a :: w) = G.stepReduced q lam s a + G.reduced q lam (G.next s a) w := by
  simp only [reduced, stepReduced, ticks, gains, Rat.natCast_add]
  grind

theorem reduced_append (q : Nat) (lam : Rat) (s : σ) (u w : List μ) :
    G.reduced q lam s (u ++ w) = G.reduced q lam s u + G.reduced q lam (G.run s u) w := by
  simp only [reduced, ticks_append, gains_append, Rat.natCast_add]
  grind

/-- Repeat a sequence `n` times. -/
def pow (c : List μ) : Nat → List μ
  | 0 => []
  | n + 1 => c ++ pow c n

theorem path_pow {s : σ} {c : List μ} (hc : G.Path s c) (h : G.run s c = s) (n : Nat) :
    G.Path s (pow c n) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [pow, path_append, h]; exact ⟨hc, ih⟩

theorem reduced_pow (q : Nat) (lam : Rat) {s : σ} {c : List μ} (h : G.run s c = s) (n : Nat) :
    G.reduced q lam s (pow c n) = n * G.reduced q lam s c := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow, reduced_append, h, ih, Rat.natCast_add]; grind

theorem scale_ratio {q : Rat} (hq : 0 < q) (l p c : Rat) :
    ((1 + l / q) * p + c / q) * q = (q + l) * p + c := by
  have : q ≠ 0 := by grind
  grind

/-- The bound on cost in units is the bound on reduced cost in ticks. -/
theorem cost_le_iff {q : Nat} (hq : 0 < q) (lam C : Rat) (s : σ) (w : List μ) :
    G.cost q s w ≤ (1 + lam / q) * G.gains s w + C / q ↔ G.reduced q lam s w ≤ C := by
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  rw [cost, div_le_iff_le_mul hq', scale_ratio hq']
  unfold reduced
  grind

theorem guarantees_iff {q : Nat} (hq : 0 < q) (lam : Rat) :
    G.Guarantees q (1 + lam / q) ↔
      ∃ C : Rat, ∀ w, G.Path G.start w → G.reduced q lam G.start w ≤ C := by
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  constructor
  · rintro ⟨C, h⟩
    refine ⟨C * q, fun w hw => (G.cost_le_iff hq _ _ _ _).1 ?_⟩
    rw [Rat.mul_div_cancel (by grind)]
    exact h w hw
  · rintro ⟨C, h⟩
    exact ⟨C / q, fun w hw => (G.cost_le_iff hq _ _ _ _).2 (h w hw)⟩

theorem ratio_form {q : Nat} (hq : 0 < q) (r : Rat) : r = 1 + (q * (r - 1)) / q := by
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  grind

theorem ratio_mono {q : Nat} (hq : 0 < q) {x y : Rat} (h : x ≤ y) : 1 + x / q ≤ 1 + y / q := by
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  have := (div_le_iff_le_mul (a := x) (b := y / q) hq').2 (by
    rw [Rat.div_mul_cancel (by grind)]; exact h)
  grind

/-- To show that a ratio is least, it is enough to compare rates in ticks. -/
theorem worstRatio_of {q : Nat} (hq : 0 < q) {x : Rat} (h : G.Guarantees q (1 + x / q))
    (hl : ∀ lam, G.Guarantees q (1 + lam / q) → x ≤ lam) : G.WorstRatio q (1 + x / q) := by
  refine ⟨h, fun r hr => ?_⟩
  rw [ratio_form hq r] at hr ⊢
  exact ratio_mono hq (hl _ hr)

/-- A number whose multiples stay bounded is not positive. -/
theorem nonpos_of_mul_le {x K : Rat} (h : ∀ n : Nat, n * x ≤ K) : x ≤ 0 := by
  by_cases hx : x ≤ 0
  · exact hx
  · have hx' : 0 < x := by grind
    have h1 := h ((K / x).ceil.toNat + 1)
    have h2 : K / x ≤ ((K / x).ceil.toNat : Rat) := by
      have h3 : ((K / x).ceil : Rat) ≤ (((K / x).ceil.toNat : Int) : Rat) :=
        Rat.intCast_le_intCast.2 (Int.self_le_toNat _)
      exact Rat.le_trans Rat.le_ceil h3
    rw [div_le_iff_le_mul hx'] at h2
    rw [Rat.natCast_add] at h1
    grind

/-- A guaranteed ratio leaves no reachable loop with positive reduced cost. -/
theorem loop_nonpos {q : Nat} (hq : 0 < q) {lam : Rat} (h : G.Guarantees q (1 + lam / q))
    {s : σ} (u : List μ) (hu : G.Path G.start u) (hs : G.run G.start u = s) {c : List μ}
    (hp : G.Path s c) (hc : G.run s c = s) : G.reduced q lam s c ≤ 0 := by
  obtain ⟨C, h⟩ := (G.guarantees_iff hq lam).1 h
  refine nonpos_of_mul_le (K := C - G.reduced q lam G.start u) fun n => ?_
  have := h (u ++ pow c n) ((G.path_append _ _ _).2 ⟨hu, hs ▸ G.path_pow hp hc n⟩)
  rw [reduced_append, hs, reduced_pow _ _ _ hc] at this
  grind

/-- A potential on an invariant set of states: no legal move has more reduced cost than the rise
of the potential. -/
structure Potential (q : Nat) (lam : Rat) (Inv : σ → Prop) (phi : σ → Rat) : Prop where
  closed : ∀ s a, Inv s → G.legal s a → Inv (G.next s a)
  step : ∀ s a, Inv s → G.legal s a → G.stepReduced q lam s a ≤ phi (G.next s a) - phi s

variable {G}

theorem Potential.reduced_le {q : Nat} {lam : Rat} {Inv : σ → Prop} {phi : σ → Rat}
    (h : G.Potential q lam Inv phi) (w : List μ) : ∀ {s : σ}, Inv s → G.Path s w →
      Inv (G.run s w) ∧ G.reduced q lam s w ≤ phi (G.run s w) - phi s := by
  induction w with
  | nil => intro s hs _; exact ⟨hs, by simp; grind⟩
  | cons a w ih =>
    intro s hs hw
    have h1 := ih (h.closed s a hs hw.1) hw.2
    have h2 := h.step s a hs hw.1
    rw [reduced_cons, run_cons]
    exact ⟨h1.1, by have := h1.2; grind⟩

/-- A bounded potential bounds every finite sequence, with an explicit constant. -/
theorem Potential.cost_le {q : Nat} (hq : 0 < q) {lam : Rat} {Inv : σ → Prop} {phi : σ → Rat}
    (h : G.Potential q lam Inv phi) (hs : Inv G.start) {B : Rat} (hB : ∀ s, Inv s → phi s ≤ B)
    {w : List μ} (hw : G.Path G.start w) :
    G.cost q G.start w ≤ (1 + lam / q) * G.gains G.start w + (B - phi G.start) / q := by
  rw [cost_le_iff G hq]
  have h1 := h.reduced_le w hs hw
  have h2 := hB _ h1.1
  have := h1.2
  grind

theorem Potential.guarantees {q : Nat} (hq : 0 < q) {lam : Rat} {Inv : σ → Prop} {phi : σ → Rat}
    (h : G.Potential q lam Inv phi) (hs : Inv G.start) {B : Rat} (hB : ∀ s, Inv s → phi s ≤ B) :
    G.Guarantees q (1 + lam / q) :=
  ⟨_, fun _ hw => h.cost_le hq hs hB hw⟩

/-- On a loop the bound holds with no constant at all. -/
theorem Potential.loop_le {q : Nat} (hq : 0 < q) {lam : Rat} {Inv : σ → Prop} {phi : σ → Rat}
    (h : G.Potential q lam Inv phi) {s : σ} (hs : Inv s) {c : List μ} (hp : G.Path s c)
    (hc : G.run s c = s) : G.cost q s c ≤ (1 + lam / q) * G.gains s c := by
  have h1 := (h.reduced_le c hs hp).2
  rw [hc] at h1
  have h2 := (cost_le_iff G hq lam 0 s c).2 (by grind)
  have h3 : (0 : Rat) / q = 0 := by rw [Rat.div_def, Rat.zero_mul]
  rwa [h3, Rat.add_zero] at h2

end Game

/-! ## Causal players -/

/-- A deterministic causal player. The state is arbitrary and may record the whole history. The
width is chosen from the state alone, before the outcome is seen. Width `0` is the safe step. -/
structure Player (σ : Type u) where
  start : σ
  width : σ → Nat
  next : σ → Nat → σ

/-- Ticks beyond `q` for width `k`: a safe step has none, an active step has `E + A k`. -/
def overhead (E A k : Nat) : Nat := if k = 0 then 0 else E + A * k

/-- The game a player faces: the adversary picks any outcome `a` up to the width, and the step
gains `a + 1`. -/
def Player.game {σ : Type u} (P : Player σ) (E A : Nat) : Game σ Nat where
  start := P.start
  legal s a := a ≤ P.width s
  over s _ := overhead E A (P.width s)
  gain _ a := a + 1
  next := P.next

end ScaledCreditCoupling
