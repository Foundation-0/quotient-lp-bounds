import Init
namespace UniversalPositivityDual
open Lean.Grind Std
attribute [local instance] Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

def total {ι : Type} (s : List ι) (f : ι → R) : R :=
  match s with
  | [] => 0
  | i :: t => f i + total t f

theorem total_nonneg {ι : Type} {s : List ι} {f : ι → R}
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ total s f := by
  induction s with
  | nil => exact Std.le_refl _
  | cons i s ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [total]
    grind

/-- Arbitrary affine lattice, with no division in the target ring. -/
theorem residue (o h : R) (j b : Int) :
    0 ≤ ((o+h*j)-(o+h*b))*((o+h*j)-(o+h*b+h)) := by
  have hi : 0 ≤ (j-b)*(j-b-1) := by
    by_cases t : j ≤ b
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have hh : 0 ≤ h^2 := OrderedRing.sq_nonneg
  have hz := OrderedRing.mul_nonneg hh (OrderedRing.nonneg_intCast_of_nonneg _ hi)
  simp only [Ring.intCast_mul, Ring.intCast_sub, Ring.intCast_one] at hz
  grind

/-- Explicit analytic inputs for a Sturm sign certificate. -/
structure SturmData (p : R → R) (l u : R) where
  variation : R → Nat
  start : 0 < p l
  equalEnds : variation l = variation u
  drop : ∀ z, l < z → z ≤ u → p z = 0 → variation u < variation l
  cross : ∀ x, l ≤ x → x ≤ u → p x < 0 → ∃ z, l < z ∧ z ≤ x ∧ p z = 0

omit [OrderedRing R] in
theorem sturm_sign {p : R → R} {l u : R} (h : SturmData p l u)
    {x : R} (a : l ≤ x) (b : x ≤ u) : 0 ≤ p x := by
  apply LinearOrder.le_of_not_lt
  intro hn
  obtain ⟨z, hz, ht, he⟩ := h.cross x a b hn
  have hv := h.drop z hz (Std.le_trans ht b) he
  rw [h.equalEnds] at hv
  omega

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem band {m : Nat → R} {d : Nat} {c : R} (hc : 0 ≤ c)
    (check : ∀ k, 2 ≤ k → k ≤ d → m k ≤ c)
    (tail : ∀ k, d < k → m k = 0) (k : Nat) (hk : 2 ≤ k) : m k ≤ c := by
  by_cases hd : k ≤ d
  · exact check k hk hd
  · rw [tail k (by omega)]
    exact hc

inductive Row : R → Prop where
  | given (x : R) (h : 0 ≤ x) : Row x
  | square (x : R) : Row (x^2)
  | split (o h : R) (j b : Int) :
      Row (((o+h*j)-(o+h*b))*((o+h*j)-(o+h*b+h)))
  | interval {p : R → R} {l u x : R} (s : SturmData p l u)
      (a : l ≤ x) (b : x ≤ u) : Row (p x)
  | spectrum {m : Nat → R} {d k : Nat} {c : R} (hc : 0 ≤ c)
      (check : ∀ i, 2 ≤ i → i ≤ d → m i ≤ c)
      (tail : ∀ i, d < i → m i = 0) (hk : 2 ≤ k) : Row (c - m k)
  | plus {x y : R} : Row x → Row y → Row (x+y)
  | times {x y : R} : Row x → Row y → Row (x*y)

theorem sound {x : R} (h : Row x) : 0 ≤ x := by
  induction h with
  | given _ ha => exact ha
  | square => exact OrderedRing.sq_nonneg
  | split => exact residue _ _ _ _
  | interval s a b => exact sturm_sign s a b
  | spectrum hc check tail hk =>
    exact OrderedAdd.sub_nonneg_iff.mpr (band hc check tail _ hk)
  | plus _ _ _ _ => grind
  | times _ _ a b => exact OrderedRing.mul_nonneg a b

structure Branch (gap : R) where
  rows : List (R × R)
  eqs : List (R × R)
  good : ∀ i ∈ rows, 0 ≤ i.1 ∧ Row i.2
  vanish : ∀ i ∈ eqs, i.2 = 0
  cancel : gap = total rows (fun i => i.1*i.2) + total eqs (fun i => i.1*i.2)

theorem weak {gap : R} (c : Branch gap) : 0 ≤ gap := by
  have h := total_nonneg (s := c.rows) (f := fun i => i.1*i.2)
    (fun i hi => OrderedRing.mul_nonneg (c.good i hi).1 (sound (c.good i hi).2))
  have e := total_nonneg (s := c.eqs) (f := fun i => i.1*i.2)
    (fun i hi => by rw [c.vanish i hi]; grind)
  rw [c.cancel]
  grind

/-- Every realization lifts to a covered branch. Multipliers of equalities
are free, while multipliers of cone rows are nonnegative. -/
theorem universalQuotientSplit {X B : Type} (feas : X → Prop)
    (labels : List B) (lifted : X → B → Prop) (value : X → R) (cap : R)
    (cover : ∀ x, feas x → ∃ b ∈ labels, lifted x b)
    (cert : ∀ x, feas x → ∀ b ∈ labels, lifted x b → Nonempty (Branch (cap - value x))) :
    ∀ x, feas x → value x ≤ cap := by
  intro x hx
  obtain ⟨b, hb, hl⟩ := cover x hx
  obtain ⟨proof⟩ := cert x hx b hb hl
  exact OrderedAdd.sub_nonneg_iff.mp (weak proof)

theorem lattice_variance (s : List Int) (o h : R) (b : Int) :
    0 ≤ total s (fun j => (o+h*j)^2 - (2*(o+h*b)+h)*(o+h*j) +
      (o+h*b)*(o+h*b+h)) := by
  apply total_nonneg
  intro j _
  have := residue o h j b
  grind

theorem support_cap {D Q m w S : R}
    (hm : 0 ≤ m) (hs : 1+w*m ≤ S) (hw : 0 ≤ w)
    (h : Q ≤ D + m*(D-S)) :
    4*w*Q ≤ 4*w*D + (D-1)^2 := by
  have hb := OrderedRing.mul_le_mul_of_nonneg_left hs hm
  have hc : Q ≤ D + m*(D-1-w*m) := by grind
  have ht := OrderedRing.mul_le_mul_of_nonneg_left hc hw
  have hn : 0 ≤ (D-1-2*w*m)^2 := OrderedRing.sq_nonneg
  grind

theorem subspace_sections (s : List Int) (b : Int) (base slope Q w D : R)
    (hs : 0 ≤ slope) (hw : 0 ≤ w)
    (inc : total s (fun j => (j : R)^2 - (2*(b : R)+1)*j + (b : R)*(b+1)) =
      base + slope*Q)
    (hq : 4*w*Q ≤ 4*w*D+(D-1)^2) :
    0 ≤ 4*w*base + slope*(4*w*D+(D-1)^2) := by
  have h := lattice_variance s (0 : R) 1 b
  simp only [Semiring.one_mul, AddCommMonoid.zero_add] at h
  rw [inc] at h
  have hx := OrderedRing.mul_nonneg hw h
  have hy := OrderedRing.mul_le_mul_of_nonneg_left hq hs
  grind

theorem isqrt_ceiling (A V M C : Nat) (hv : 0 < V) (hd : M*V ≤ A)
    (gap : C < (A-M*V)*(A-M*V)) :
    M ≤ (A - 1 - Nat.sqrt C) / V := by
  have hi : Nat.sqrt C < A-M*V := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul h h
    have := Nat.sqrt_le C
    omega
  apply (Nat.le_div_iff_mul_le hv).mpr
  omega

theorem covering (volume scale size : R) (d : Branch (scale*size-volume)) :
    volume ≤ scale*size := OrderedAdd.sub_nonneg_iff.mp (weak d)

theorem cover_binary (M : Nat) (h : 2^27 * 300004389 ≤ 105754368200 * M) :
    380750 ≤ M := by omega

/-- The half-line quadratic module, with the shift exposed. -/
def sos (s : List (R × R)) : R := total s (fun a => a.1*a.2^2)

theorem sos_ok (s : List (R × R)) (h : ∀ a ∈ s, 0 ≤ a.1) : 0 ≤ sos s :=
  total_nonneg (fun a ha => OrderedRing.mul_nonneg (h a ha) OrderedRing.sq_nonneg)

def OnRay (p : R → R) (l : R) : Prop :=
  ∀ x, l ≤ x → ∃ a b : List (R × R),
    (∀ i ∈ a, 0 ≤ i.1) ∧ (∀ i ∈ b, 0 ≤ i.1) ∧ p x = sos a + (x-l)*sos b

theorem ray_sign {p : R → R} {l x : R} (cert : OnRay p l) (hx : l ≤ x) :
    0 ≤ p x := by
  obtain ⟨a,b,ha,hb,he⟩ := cert x hx
  have h := sos_ok a ha
  have t := OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hx) (sos_ok b hb)
  rw [he]
  grind

/-- The two sums are the off-diagonal loss and nonconstant Fourier gain.
The transform and summation identity enter through balance. -/
theorem cohn_elkies (P Q : R → R) (l lhs rhs : R) (off freq : List (R × R))
    (p : OnRay (fun x => -P x) l) (q : OnRay Q 0)
    (a : ∀ i ∈ off, 0 ≤ i.1 ∧ l ≤ i.2)
    (b : ∀ i ∈ freq, 0 ≤ i.1 ∧ 0 ≤ i.2)
    (balance : lhs + total freq (fun i => i.1*Q i.2) =
      rhs - total off (fun i => i.1*(-P i.2))) : lhs ≤ rhs := by
  have hu := total_nonneg (s := off) (f := fun i => i.1*(-P i.2))
    (fun i hi => OrderedRing.mul_nonneg (a i hi).1 (ray_sign (p := fun x => -P x) (x := i.2) p (a i hi).2))
  have hv := total_nonneg (s := freq) (f := fun i => i.1*Q i.2)
    (fun i hi => OrderedRing.mul_nonneg (b i hi).1 (ray_sign q (b i hi).2))
  grind

theorem spherical_design (n f1 c0 : R) (extra harm : List (R × R))
    (hp : ∀ a ∈ extra, 0 ≤ a.1 ∧ 0 ≤ a.2)
    (hn : ∀ a ∈ harm, a.1 ≤ 0 ∧ 0 ≤ a.2)
    (identity : n*f1 + total extra (fun a => a.1*a.2) =
      c0*n^2 - total harm (fun a => (-a.1)*a.2)) :
    n*f1 ≤ c0*n^2 := by
  have he := total_nonneg (s := extra) (f := fun a => a.1*a.2)
    (fun a ha => OrderedRing.mul_nonneg (hp a ha).1 (hp a ha).2)
  have hh := total_nonneg (s := harm) (f := fun a => (-a.1)*a.2)
    (fun a ha => OrderedRing.mul_nonneg (show 0 ≤ -a.1 from by
      have := (hn a ha).1; grind) (hn a ha).2)
  grind

/-- One step of the tail estimate for normalized ultraspherical moments. -/
def energy (x a b : R) := a^2 - 2*x*a*b + b^2

theorem energy_step (x a b r : R) (hr : r^2 ≤ 1) :
    energy x (x*a+r*(x*a-b)) a ≤ energy x a b := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right hr
    (show 0 ≤ (x*a-b)^2 from OrderedRing.sq_nonneg)
  unfold energy
  grind

theorem energy_tail (x : R) (P r : Nat → R) (k n : Nat) (hn : k ≤ n)
    (small : ∀ i, k ≤ i → (r i)^2 ≤ 1)
    (recurrence : ∀ i, k ≤ i → P (i+2) = x*P (i+1)+r i*(x*P (i+1)-P i)) :
    (1-x^2)*(P (n+1))^2 ≤ energy x (P (k+1)) (P k) := by
  have bound : energy x (P (n+1)) (P n) ≤ energy x (P (k+1)) (P k) := by
    induction n with
    | zero =>
      have : k = 0 := by omega
      subst k
      exact Std.le_refl _
    | succ i ih =>
      by_cases he : k = i+1
      · subst k
        exact Std.le_refl _
      have hi : k ≤ i := by omega
      rw [recurrence i hi]
      exact Std.le_trans (energy_step _ _ _ _ (small i hi)) (ih hi)
  have h : 0 ≤ (x*P (n+1)-P n)^2 := OrderedRing.sq_nonneg
  unfold energy at *
  grind

theorem landau_all_degrees (m : Nat → R) (d : Nat) (s : List Nat)
    (a : Nat → R) (A B : R) (ha : ∀ k ∈ s, 2 ≤ k ∧ 0 ≤ a k)
    (finite : ∀ k, 2 ≤ k → k ≤ d → m k ≤ 1)
    (tail : ∀ k, d < k → m k = 0)
    (pairing : 0 ≤ A*m 0+B*m 1+total s (fun k => a k*m k)) :
    (1-m 1)*B-m 0*A ≤ B+total s a := by
  have h : total s (fun k => a k*m k) ≤ total s a := by
    clear pairing
    induction s with
    | nil => exact Std.le_refl _
    | cons k s ih =>
      obtain ⟨ht,hp⟩ := ha k (by simp)
      have hx := ih (fun i hi => ha i (List.mem_cons_of_mem _ hi))
      have hm := sound (Row.spectrum OrderedRing.zero_le_one finite tail ht)
      have hc := OrderedRing.mul_nonneg hp hm
      rw [total, total]
      grind
  grind

/-- Endpoint interpolation in r. The square-root chord inequality
follows from the two square identities and nonnegative weights. -/
theorem landau_interval (a b L u v x t : R) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hl : 0 ≤ L) (hx : 0 ≤ x)
    (mix : x^2 = t*u^2+(1-t)*v^2)
    (left : L*(u-1)^2 ≤ a*u^2+b) (right : L*(v-1)^2 ≤ a*v^2+b) :
    L*(x-1)^2 ≤ a*x^2+b := by
  have he : 0 ≤ 1-t := OrderedAdd.sub_nonneg_iff.mpr hs
  have chord : t*u+(1-t)*v ≤ x := by
    have hh := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht he)
      (show 0 ≤ (u-v)^2 from OrderedRing.sq_nonneg)
    apply LinearOrder.le_of_not_lt
    intro h
    have hp := OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr h)
      (show 0 < t*u+(1-t)*v+x by grind)
    grind
  have hw := OrderedRing.mul_le_mul_of_nonneg_left chord hl
  have hu := OrderedRing.mul_le_mul_of_nonneg_left left ht
  have hv := OrderedRing.mul_le_mul_of_nonneg_left right he
  have hz := congrArg (fun z => (a-L)*z) mix
  grind

/-- Rank consequences of the product lemma for non-antipodal components. -/
theorem design_five_rank (n c h r : Nat) (size : n ≤ 33) (hr : 2 ≤ r) (hd : r ≤ 5)
    (cap : 2*h ≤ r*(r+1)) (tr : 15*c ≤ n*h) (lift : 2*h+r ≤ c+1) :
    False := by
  have ht := Nat.mul_le_mul_right h size
  have : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases this with h2|h3|h4|h5 <;> subst r <;> omega

theorem design_seven_rank (n c h r : Nat) (size : n ≤ 73) (hr : 2 ≤ r) (hd : r ≤ 5)
    (cap : 6*h ≤ r*(r+1)*(r+2)) (tr : 35*c ≤ n*h) (lift : 2*h+r ≤ c+1) :
    False := by
  have ht := Nat.mul_le_mul_right h size
  have : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases this with h2|h3|h4|h5 <;> subst r <;> omega

theorem seidel_gap (j : Int) (h : 15*j^2 = 28) : False := by
  have h₁ := residue (0 : Int) 1 j 1
  have h₂ := residue (0 : Int) 1 j (-2)
  simp at h₁ h₂
  grind


/-- End-to-end use of an exhaustive disjunction and the lattice generator.
Here f and g represent the column identities on the two parity branches. -/
theorem two_branch {X : Type} (realized : X → Prop) (value : X → R)
    (cap : R) (parity : X → Nat) (o h : R) (j : X → Int) (w : R)
    (hw : 0 ≤ w) (exhaustive : ∀ x, realized x → parity x ≤ 1)
    (id : ∀ x, realized x → ∀ b : Nat, b ≤ 1 → parity x = b →
      cap - value x = w * (((o+h*j x)-(o+h*(b : Int)))*
        ((o+h*j x)-(o+h*(b : Int)+h)))) :
    ∀ x, realized x → value x ≤ cap := by
  apply universalQuotientSplit realized [0,1] (fun x b => parity x = b) value cap
  · intro x hx
    exact ⟨parity x, by have := exhaustive x hx; simp; omega, rfl⟩
  · intro x hx b _ hb
    have h₁ := id x hx b (by rw [← hb]; exact exhaustive x hx) hb
    refine ⟨⟨[(w, ((o+h*j x)-(o+h*(b : Int)))*((o+h*j x)-(o+h*(b : Int)+h)))],
      [], ?_, ?_, ?_⟩⟩
    · intro i hi
      simp only [List.mem_singleton] at hi
      subst i
      exact ⟨hw, Row.split o h (j x) (b : Int)⟩
    · simp
    · simp only [total]
      grind

theorem family_threshold (a b c t u : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (feasible : c ≤ a*t^2+b*t) (negative : a*u^2+b*u < c) :
    u < t := by
  apply LinearOrder.lt_of_not_le
  intro h
  have sq := OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr h)
    (show 0 ≤ u+t by grind)
  have hs := OrderedRing.mul_le_mul_of_nonneg_left (show t^2 ≤ u^2 by grind) ha
  have hl := OrderedRing.mul_le_mul_of_nonneg_left h hb
  grind

/-- Zero support of the smoothing autocorrelation past the last sample. -/
def autocorr (s : List R) (k : Nat) : R :=
  total (s.zip (s.drop k)) (fun pair => pair.1*pair.2)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem cutoff (s : List R) (k : Nat) (h : s.length ≤ k) :
    autocorr s k = 0 := by
  unfold autocorr
  rw [List.drop_eq_nil_of_le h]
  simp [total]

/-- A squared-modulus kernel has the required sign in the cosine chart. -/
theorem circle_square (A B x : R) (hx : x^2 ≤ 1) :
    0 ≤ A^2+(1-x^2)*B^2 :=
  sound (Row.plus (.square A) (.times (.given _ (OrderedAdd.sub_nonneg_iff.mpr hx)) (.square B)))

/-- Discrete Sturm elimination on a path. Each positive pivot r removes
a vertex from the shifted path matrix. The last pivot may vanish. -/
inductive Pivots (M : R) : R → Nat → Prop where
  | last (r : R) (hr : 0 ≤ r) : Pivots M r 0
  | step (r b : R) (n : Nat) (hr : 0 < r) (eq : r*b+1 = M*r)
      (next : Pivots M b n) : Pivots M r (n+1)

def pathGap (M r x : R) : List R → R
  | [] => r*x^2
  | y::ys => r*x^2-2*x*y + pathGap M M y ys

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem pivot_shift (M r b x : R) (xs : List R) :
    pathGap M r x xs = (r-b)*x^2 + pathGap M b x xs := by
  cases xs <;> simp only [pathGap] <;> grind

theorem sturm_path {M r : R} {n : Nat} (p : Pivots M r n)
    (x : R) (xs : List R) (len : xs.length = n) : 0 ≤ pathGap M r x xs := by
  induction p generalizing xs x with
  | last r hr =>
    have : xs = [] := by simpa using len
    rw [this,pathGap]
    exact OrderedRing.mul_nonneg hr OrderedRing.sq_nonneg
  | step r b n hr eq _ ih =>
    cases xs with
    | nil => simp at len
    | cons y ys =>
      have t := ih y ys (by simpa using len)
      have hn : 0 ≤ r*x^2 - 2*x*y + (M-b)*y^2 := by
        apply LinearOrder.le_of_not_lt
        intro neg
        have hh := OrderedRing.mul_neg_of_pos_of_neg hr neg
        have hsq : 0 ≤ (r*x-y)^2 := OrderedRing.sq_nonneg
        have he := congrArg (fun z => z*y^2) eq
        grind
      rw [pathGap, pivot_shift M M b y ys]
      grind

theorem s4_seven (n : Nat) (lp : 73 ≤ n)
    (structureStep : (∃ j : Nat, n = 2*j) ∨
       ∃ c h r : Nat, 2 ≤ r ∧ r ≤ 5 ∧ 6*h ≤ r*(r+1)*(r+2) ∧
         35*c ≤ n*h ∧ 2*h+r ≤ c+1) :
    74 ≤ n := by
  rcases structureStep with ⟨j,h⟩|⟨c,h,r,hr,hd,hc,ht,hl⟩
  · omega
  · by_cases he : n ≤ 73
    · exact False.elim (design_seven_rank n c h r he hr hd hc ht hl)
    · omega

theorem s4_five (n : Nat) (lp : 30 ≤ n)
    (structureStep : (∃ j : Nat, n = 2*j) ∨
       ∃ c h r : Nat, 2 ≤ r ∧ r ≤ 5 ∧ 2*h ≤ r*(r+1) ∧
         15*c ≤ n*h ∧ 2*h+r ≤ c+1)
    (tight : n = 30 → ∃ i : Int, i^2 = 7)
    (excess : n = 32 → ∃ i : Int, 15*i^2 = 28) :
    34 ≤ n := by
  rcases structureStep with ⟨j,h⟩|⟨c,h,r,hr,hd,hc,ht,hl⟩
  · by_cases small : n < 34
    · have : n = 30 ∨ n = 32 := by omega
      rcases this with h1|h2
      · obtain ⟨i,hi⟩ := tight h1
        have hj := residue (0 : Int) 1 i 2
        have hk := residue (0 : Int) 1 i (-3)
        simp at hj hk
        have ho : -2 ≤ i ∧ i ≤ 2 := by grind
        have hp := Int.mul_nonneg (show 0 ≤ i+2 by omega) (show 0 ≤ 2-i by omega)
        grind
      · obtain ⟨i,hi⟩ := excess h2
        exact False.elim (seidel_gap i hi)
    · omega
  · by_cases he : n ≤ 33
    · exact False.elim (design_five_rank n c h r he hr hd hc ht hl)
    · omega

end UniversalPositivityDual
