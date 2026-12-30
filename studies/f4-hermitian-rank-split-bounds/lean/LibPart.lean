/-! ## Part 0. GF(2) bit-vector algebra (rows of parity-check matrices are `Nat` bitmasks) -/

/-- parity of the bits of `x` at positions `< f`. -/
def parF : Nat → Nat → Bool
  | 0, _ => false
  | f+1, x => Bool.xor (parF f x) (x.testBit f)

theorem bxor4 (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem parF_xor (f a b : Nat) : parF f (a ^^^ b) = Bool.xor (parF f a) (parF f b) := by
  induction f with
  | zero => rfl
  | succ f ih =>
    simp only [parF, ih, Nat.testBit_xor]
    exact bxor4 _ _ _ _

theorem parF_zero (f : Nat) : parF f 0 = false := by
  induction f with
  | zero => rfl
  | succ f ih => simp only [parF, ih, Nat.zero_testBit]; rfl

/-- GF(2) inner product of two length-`N` vectors. -/
def dot (N a b : Nat) : Bool := parF N (a &&& b)

theorem and_xor_distrib (a c b : Nat) : (a ^^^ c) &&& b = (a &&& b) ^^^ (c &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases c.testBit i <;> cases b.testBit i <;> rfl

theorem dot_xor_left (N a c b : Nat) : dot N (a ^^^ c) b = Bool.xor (dot N a b) (dot N c b) := by
  unfold dot
  rw [and_xor_distrib, parF_xor]

theorem dot_zero_left (N b : Nat) : dot N 0 b = false := by
  unfold dot
  rw [Nat.zero_and]
  exact parF_zero N

/-- XOR of the rows selected by the bits of `m` (bit `i` selects row `i`). -/
def xorMask : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, m => (if m % 2 = 1 then r else 0) ^^^ xorMask rs (m / 2)

/-- every GF(2) combination of rows orthogonal to `z` is orthogonal to `z`. -/
theorem dot_xorMask_false (N z : Nat) :
    ∀ (rows : List Nat), (∀ r ∈ rows, dot N r z = false) → ∀ m, dot N (xorMask rows m) z = false
  | [], _, _ => by simp only [xorMask]; exact dot_zero_left N z
  | r :: rs, h, m => by
    simp only [xorMask]
    rw [dot_xor_left]
    have h1 : dot N (if m % 2 = 1 then r else 0) z = false := by
      split
      · exact h r (List.mem_cons_self ..)
      · exact dot_zero_left N z
    rw [h1, dot_xorMask_false N z rs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) (m / 2)]
    rfl

/-- `x` is NOT in the row space of `rows` as soon as some `z` is orthogonal to every row
but not to `x`. -/
theorem not_in_rowspace (N z x : Nat) (rows : List Nat)
    (hz : ∀ r ∈ rows, dot N r z = false) (hx : dot N x z = true) :
    ∀ m, xorMask rows m ≠ x := by
  intro m hm
  have := dot_xorMask_false N z rows hz m
  rw [hm, hx] at this
  exact Bool.noConfusion this

/-- number of set bits below position `f`. -/
def popc : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, x => popc f x + (if x.testBit f then 1 else 0)

/-! ### echelon certificate => linear independence over GF(2) -/

def allClear (p : Nat) : List Nat → Bool
  | [] => true
  | e :: E => !(e.testBit p) && allClear p E

def goodEch : List Nat → List Nat → Bool
  | [], [] => true
  | e :: E, p :: P => e.testBit p && allClear p E && goodEch E P
  | _, _ => false

def xorSel : List Nat → List Bool → Nat
  | e :: E, s :: S => (if s then e else 0) ^^^ xorSel E S
  | _, _ => 0

theorem xorSel_clear (p : Nat) :
    ∀ (E : List Nat) (S : List Bool), allClear p E = true → (xorSel E S).testBit p = false
  | [], S, _ => by cases S <;> simp [xorSel, Nat.zero_testBit]
  | e :: E, [], _ => by simp [xorSel, Nat.zero_testBit]
  | e :: E, s :: S, h => by
    simp only [allClear, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [xorSel, Nat.testBit_xor, xorSel_clear p E S h.2]
    cases s <;> simp [h.1, Nat.zero_testBit]

/-- rows with distinct echelon pivots are linearly independent over GF(2):
no nonempty selection XORs to zero. -/
theorem indep_of_goodEch :
    ∀ (E P : List Nat) (S : List Bool), goodEch E P = true → S.length = E.length →
      S.any id = true → xorSel E S ≠ 0
  | [], [], S, _, hl, ha => by
    cases S with
    | nil => simp at ha
    | cons s S => simp at hl
  | [], _ :: _, _, h, _, _ => by simp [goodEch] at h
  | _ :: _, [], _, h, _, _ => by simp [goodEch] at h
  | e :: E, p :: P, S, h, hl, ha => by
    simp only [goodEch, Bool.and_eq_true] at h
    obtain ⟨⟨he, hc⟩, hg⟩ := h
    cases S with
    | nil => simp at hl
    | cons s S =>
      cases s with
      | true =>
        intro h0
        have hb : (xorSel (e :: E) (true :: S)).testBit p = true := by
          simp [xorSel, Nat.testBit_xor, xorSel_clear p E S hc, he]
        rw [h0, Nat.zero_testBit] at hb
        exact Bool.noConfusion hb
      | false =>
        have hl' : S.length = E.length := by simpa using hl
        have ha' : S.any id = true := by simpa using ha
        have := indep_of_goodEch E P S hg hl' ha'
        simp only [xorSel]
        intro h0
        apply this
        simpa using h0

/-! ## Part 1. Integer sums over lists (pure `Init`) -/

def total {α : Type} (s : List α) (f : α → Int) : Int :=
  s.foldr (fun a acc => f a + acc) 0

section totals
variable {α β : Type}

@[simp] theorem total_nil (f : α → Int) : total [] f = 0 := rfl
@[simp] theorem total_cons (a : α) (s : List α) (f : α → Int) :
    total (a :: s) f = f a + total s f := rfl

theorem total_add (s : List α) (f g : α → Int) :
    total s (fun a => f a + g a) = total s f + total s g := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [total_cons, ih]; omega

theorem total_neg (s : List α) (f : α → Int) :
    total s (fun a => - f a) = - total s f := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [total_cons, ih]; omega

theorem total_mul_left (s : List α) (c : Int) (f : α → Int) :
    total s (fun a => c * f a) = c * total s f := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [total_cons, ih, Int.mul_add]

theorem total_le (s : List α) (f g : α → Int) (h : ∀ a ∈ s, f a ≤ g a) :
    total s f ≤ total s g := by
  induction s with
  | nil => exact Int.le_refl _
  | cons a s ih =>
    simp only [total_cons]
    exact Int.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem total_const_zero (s : List α) : total s (fun _ => (0:Int)) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [total_cons, ih]; rfl

theorem total_nonneg (s : List α) (f : α → Int) (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ total s f := by
  have := total_le s (fun _ => 0) f h
  rw [total_const_zero] at this
  exact this

theorem total_zero_of_nonneg (s : List α) (f : α → Int) (h : ∀ a ∈ s, 0 ≤ f a)
    (h0 : total s f = 0) : ∀ a ∈ s, f a = 0 := by
  induction s with
  | nil => intro a ha; cases ha
  | cons b s ih =>
    intro a ha
    have hb := h b (List.mem_cons_self ..)
    have hs := total_nonneg s f (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp only [total_cons] at h0
    have hs0 : total s f = 0 := by omega
    rcases List.mem_cons.mp ha with rfl | ha'
    · omega
    · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) hs0 a ha'

theorem total_swap (s : List α) (t : List β) (F : α → β → Int) :
    total s (fun a => total t (fun b => F a b)) = total t (fun b => total s (fun a => F a b)) := by
  induction s with
  | nil =>
    simp only [total_nil]
    induction t with
    | nil => rfl
    | cons b t ih => simp only [total_cons, ← ih]; rfl
  | cons a s ih =>
    simp only [total_cons, ih]
    rw [← total_add]

theorem total_congr (s : List α) (f g : α → Int) (h : ∀ a ∈ s, f a = g a) :
    total s f = total s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [total_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

end totals
