import GrandBraid.Basic

/-!
# Polynomials as coefficient lists

A polynomial of degree below `n` with `n` distinct rational zeros vanishes, and it cannot change
sign `n` times along increasing rational samples. The second fact is proved with divided
differences, so no real numbers and no intermediate value theorem are needed.
-/

namespace GrandBraid

/-- The value of `c₀ + c₁ t + c₂ t² + ...`. -/
def eval : List Rat → Rat → Rat
  | [], _ => 0
  | c :: p, t => c + t * eval p t

@[simp] theorem eval_nil (t : Rat) : eval [] t = 0 := rfl
@[simp] theorem eval_cons (c : Rat) (p : List Rat) (t : Rat) :
    eval (c :: p) t = c + t * eval p t := rfl

/-- Sum of two coefficient lists. -/
def padd : List Rat → List Rat → List Rat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple of a coefficient list. -/
def pscale (c : Rat) (p : List Rat) : List Rat := p.map (c * ·)

/-- Product of two coefficient lists. -/
def pmul : List Rat → List Rat → List Rat
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

theorem eval_padd (p q : List Rat) (t : Rat) : eval (padd p q) t = eval p t + eval q t := by
  induction p generalizing q with
  | nil => simp [padd]; grind
  | cons a p ih =>
    cases q with
    | nil => simp [padd]; grind
    | cons b q => simp [padd, ih]; grind

theorem length_padd_le {p q : List Rat} {n : Nat} (hp : p.length ≤ n) (hq : q.length ≤ n) :
    (padd p q).length ≤ n := by
  induction p generalizing q n with
  | nil => simpa [padd] using hq
  | cons a p ih =>
    cases q with
    | nil => simpa [padd] using hp
    | cons b q =>
      cases n with
      | zero => simp at hp
      | succ n =>
        simp only [padd, List.length_cons, Nat.add_le_add_iff_right] at *
        exact ih hp hq

theorem eval_pscale (c : Rat) (p : List Rat) (t : Rat) : eval (pscale c p) t = c * eval p t := by
  induction p with
  | nil => simp [pscale]
  | cons a p ih => simp only [pscale, List.map_cons, eval_cons] at *; rw [ih]; grind

@[simp] theorem length_pscale (c : Rat) (p : List Rat) : (pscale c p).length = p.length := by
  simp [pscale]

theorem eval_pmul (p q : List Rat) (t : Rat) : eval (pmul p q) t = eval p t * eval q t := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih => simp only [pmul, eval_padd, eval_pscale, eval_cons, ih]; grind

theorem length_pmul_le {p q : List Rat} {a b : Nat} (hp : p.length ≤ a + 1)
    (hq : q.length ≤ b + 1) : (pmul p q).length ≤ a + b + 1 := by
  induction p generalizing a with
  | nil => simp [pmul]
  | cons c p ih =>
    simp only [pmul]
    refine length_padd_le (by simp; omega) ?_
    cases a with
    | zero =>
      have : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hp)
      subst this; simp [pmul]
    | succ a =>
      have := ih (a := a) (by simpa using hp)
      simp only [List.length_cons]; omega

theorem eval_append (p q : List Rat) (t : Rat) :
    eval (p ++ q) t = eval p t + t ^ p.length * eval q t := by
  induction p with
  | nil => simp; grind
  | cons a p ih => simp only [List.cons_append, eval_cons, ih, List.length_cons, Rat.pow_succ]; grind

/-! ## Zeros -/

/-- Synthetic division by `t - r`. -/
def quot : List Rat → Rat → List Rat
  | [], _ => []
  | _ :: p, r => padd p (pscale r (quot p r))

theorem eval_quot (p : List Rat) (r t : Rat) :
    eval p t - eval p r = (t - r) * eval (quot p r) t := by
  induction p with
  | nil => simp [quot]; grind
  | cons a p ih => simp only [quot, eval_cons, eval_padd, eval_pscale]; grind

theorem length_quot_le (p : List Rat) (r : Rat) : (quot p r).length ≤ p.length - 1 := by
  induction p with
  | nil => simp [quot]
  | cons a p ih =>
    simp only [quot, List.length_cons, Nat.add_sub_cancel]
    exact length_padd_le (Nat.le_refl _) (by simp; omega)

/-- A polynomial with at least as many distinct zeros as coefficients is zero everywhere. -/
theorem eval_zero_of_roots (p rs : List Rat) (hlen : p.length ≤ rs.length) (hd : rs.Nodup)
    (h : ∀ r ∈ rs, eval p r = 0) (t : Rat) : eval p t = 0 := by
  induction rs generalizing p t with
  | nil =>
    have : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst this; rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have hq : ∀ s, eval (quot p r) s = 0 := by
      intro s
      refine ih (quot p r) ?_ (List.nodup_cons.mp hd).2 ?_ s
      · have := length_quot_le p r; simp at hlen; omega
      · intro s hs
        have h1 := eval_quot p r s
        rw [h s (by simp [hs]), hr] at h1
        have hne : s ≠ r := fun e => (List.nodup_cons.mp hd).1 (e ▸ hs)
        have : (s - r) * eval (quot p r) s = 0 := by grind
        rcases Rat.mul_eq_zero.mp this with e | e
        · grind
        · exact e
    have := eval_quot p r t
    rw [hq t, hr] at this; grind

/-! ## Sign changes along increasing samples -/

/-- `f` changes sign `n` times along the increasing samples `t 0 < t 1 < ... < t n`, all taken
from the domain `D`. -/
structure Alternates (D f : Rat → Rat) (t : Nat → Rat) (n : Nat) : Prop where
  mem : ∀ i, i ≤ n → 0 < D (t i)
  lt : ∀ i, i < n → t i < t (i + 1)
  flip : ∀ i, i < n → f (t i) * f (t (i + 1)) < 0

/-- Divided differences on the samples `t i, ..., t (i + n)`. -/
def divdiff (t : Nat → Rat) (f : Rat → Rat) : Nat → Nat → Rat
  | i, 0 => f (t i)
  | i, n + 1 => (divdiff t f (i + 1) n - divdiff t f i n) / (t (i + n + 1) - t i)

theorem samples_lt {t : Nat → Rat} {m : Nat} (h : ∀ i, i < m → t i < t (i + 1)) (i n : Nat)
    (hn : i + n < m) : t i < t (i + n + 1) := by
  induction n with
  | zero => exact h i hn
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := h (i + n + 1) (by omega)
    have e : i + (n + 1) + 1 = i + n + 1 + 1 := by omega
    rw [e]; grind

theorem divdiff_sign {t : Nat → Rat} {f : Rat → Rat} {m : Nat}
    (hlt : ∀ i, i < m → t i < t (i + 1)) (hf : ∀ i, i < m → f (t i) * f (t (i + 1)) < 0)
    (n i : Nat) (h : i + n ≤ m) (h0 : f (t i) ≠ 0) :
    0 < divdiff t f i n * f (t (i + n)) := by
  induction n generalizing i with
  | zero =>
    simp only [divdiff, Nat.add_zero]
    rcases lt_tri (f (t i)) 0 with h | h | h
    · have := Rat.mul_pos (show 0 < -f (t i) by grind) (show 0 < -f (t i) by grind); grind
    · exact absurd h h0
    · exact Rat.mul_pos h h
  | succ n ih =>
    have h1 : f (t (i + 1)) ≠ 0 := by
      intro e; have := hf i (by omega); rw [e] at this; grind
    have a := ih (i + 1) (by omega) h1
    have b := ih i (by omega) h0
    have c := hf (i + n) (by omega)
    have d := samples_lt hlt i n (by omega)
    have e1 : i + 1 + n = i + n + 1 := by omega
    rw [e1] at a
    have e2 : i + (n + 1) = i + n + 1 := by omega
    rw [e2]
    simp only [divdiff]
    generalize divdiff t f (i + 1) n = A at *
    generalize divdiff t f i n = B at *
    generalize f (t (i + n)) = u at *
    generalize f (t (i + n + 1)) = v at *
    have hb : B * v < 0 := by
      have p := Rat.mul_pos b (show 0 < -(u * v) by grind)
      have u2 : 0 < u * u := by
        rcases lt_tri u 0 with h | h | h
        · have := Rat.mul_pos (show 0 < -u by grind) (show 0 < -u by grind); grind
        · subst h; grind
        · exact Rat.mul_pos h h
      have : 0 < (u * u) * (-(B * v)) := by grind
      have := (Rat.mul_pos_iff_of_pos_left u2).mp this
      grind
    have hd : 0 < (t (i + n + 1) - t i)⁻¹ := Rat.inv_pos.mpr (by grind)
    have := Rat.mul_pos hd (show 0 < A * v - B * v by grind)
    rw [Rat.div_def]; grind

theorem divdiff_eval {t : Nat → Rat} {m : Nat} (hlt : ∀ i, i < m → t i < t (i + 1))
    (p : List Rat) (n i : Nat) (h : i + n ≤ m) (hp : p.length ≤ n) :
    divdiff t (eval p) i n = 0 := by
  -- the zero polynomial
  have nil : ∀ n i, divdiff t (eval []) i n = 0 := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih => intro i; simp only [divdiff, ih]; rw [Rat.div_def]; grind
  -- constants
  have const : ∀ (c : Rat) n i, divdiff t (fun _ => c) i (n + 1) = 0 := by
    intro c n
    induction n with
    | zero => intro i; simp only [divdiff]; rw [Rat.div_def]; grind
    | succ n ih => intro i; rw [divdiff, ih, ih, Rat.div_def]; grind
  -- product rule for `t * q`
  have shift : ∀ (g : Rat → Rat) n i, i + (n + 1) ≤ m →
      divdiff t (fun s => s * g s) i (n + 1) =
        t i * divdiff t g i (n + 1) + divdiff t g (i + 1) n := by
    intro g n
    induction n with
    | zero =>
      intro i hi
      have := samples_lt hlt i 0 (by omega)
      simp only [divdiff, Nat.add_zero] at *
      have hne : t (i + 1) - t i ≠ 0 := by grind
      rw [Rat.div_def, Rat.div_def]
      have := Rat.mul_inv_cancel _ hne
      grind
    | succ n ih =>
      intro i hi
      have s := samples_lt hlt i (n + 1) (by omega)
      have s1 := samples_lt hlt (i + 1) n (by omega)
      have e : i + (n + 1) + 1 = i + 1 + n + 1 := by omega
      rw [divdiff, ih i (by omega), ih (i + 1) (by omega)]
      rw [show divdiff t g i (n + 1 + 1) =
        (divdiff t g (i + 1) (n + 1) - divdiff t g i (n + 1)) / (t (i + (n + 1) + 1) - t i) from rfl]
      rw [e] at *
      have hne : t (i + 1 + n + 1) - t i ≠ 0 := by grind
      have hne1 : t (i + 1 + n + 1) - t (i + 1) ≠ 0 := by grind
      have r : divdiff t g (i + 1) (n + 1) * (t (i + 1 + n + 1) - t (i + 1)) =
          divdiff t g (i + 1 + 1) n - divdiff t g (i + 1) n := by
        rw [divdiff, Rat.div_mul_cancel hne1]
      generalize divdiff t g (i + 1) (n + 1) = A at *
      generalize divdiff t g i (n + 1) = B at *
      generalize divdiff t g (i + 1 + 1) n = C at *
      generalize divdiff t g (i + 1) n = D at *
      rw [Rat.div_def, Rat.div_def]
      have := Rat.mul_inv_cancel _ hne
      grind
  have add : ∀ (f g : Rat → Rat) n i,
      divdiff t (fun s => f s + g s) i n = divdiff t f i n + divdiff t g i n := by
    intro f g n
    induction n with
    | zero => intro i; rfl
    | succ n ih => intro i; simp only [divdiff, ih, Rat.div_def]; grind
  induction p generalizing n i with
  | nil => exact nil n i
  | cons c p ih =>
    cases n with
    | zero => simp at hp
    | succ n =>
      have hp' : p.length ≤ n := by simpa using hp
      have : eval (c :: p) = fun s => (fun _ => c) s + (fun s => s * eval p s) s := rfl
      rw [this, add, const, shift _ _ _ h, ih (n + 1) i h (by omega), ih n (i + 1) (by omega) hp']
      grind

/-- A polynomial with `n` coefficients changes sign at most `n - 1` times. -/
theorem flips_lt_length {D : Rat → Rat} {t : Nat → Rat} {n : Nat} (p : List Rat)
    (h : Alternates D (eval p) t n) (hn : 0 < n) : n < p.length := by
  refine Nat.lt_of_not_le fun hle => ?_
  have h0 : eval p (t 0) ≠ 0 := by
    intro e; have := h.flip 0 hn; rw [e] at this; grind
  have a := divdiff_sign h.lt h.flip n 0 (by omega) h0
  rw [divdiff_eval h.lt p n 0 (by omega) hle] at a
  grind

/-! ## Products of linear factors -/

/-- `(1 + t x₁)(1 + t x₂)...` -/
def linProd (X : List Rat) (t : Rat) : Rat := prod (X.map fun x => 1 + t * x)

/-- Coefficients of `linProd`. -/
def linCoeffs : List Rat → List Rat
  | [] => [1]
  | x :: X => pmul [1, x] (linCoeffs X)

theorem eval_linCoeffs (X : List Rat) (t : Rat) : eval (linCoeffs X) t = linProd X t := by
  induction X with
  | nil => simp [linCoeffs, linProd]; grind
  | cons x X ih =>
    simp only [linCoeffs, eval_pmul, ih, linProd, List.map_cons, prod_cons, eval_cons, eval_nil]
    grind

/-- The coefficients of `linProd` strictly between the constant and the top one. -/
def inner : List Rat → List Rat
  | [] => []
  | [_] => []
  | x :: y :: X => padd (x :: pscale x (inner (y :: X))) (inner (y :: X) ++ [prod (y :: X)])

theorem length_inner (X : List Rat) : (inner X).length ≤ X.length - 1 := by
  match X with
  | [] => simp [inner]
  | [_] => simp [inner]
  | x :: y :: X =>
    have ih := length_inner (y :: X)
    simp only [List.length_cons, Nat.add_sub_cancel] at *
    simp only [inner]
    exact length_padd_le (by simp; omega) (by simp; omega)

/-- `inner` has its exact expected length. -/
theorem length_inner_eq (x : Rat) (X : List Rat) : (inner (x :: X)).length = X.length := by
  have pa : ∀ p q : List Rat, p.length = q.length → (padd p q).length = p.length := by
    intro p
    induction p with
    | nil => intro q h; simpa [padd] using h.symm
    | cons a p ih =>
      intro q h
      cases q with
      | nil => simp at h
      | cons b q => simp only [padd, List.length_cons] at *; rw [ih q (by omega)]
  induction X generalizing x with
  | nil => rfl
  | cons y X ih =>
    simp only [inner]
    rw [pa _ _ (by simp [ih])]; simp [ih]

theorem linProd_split (x : Rat) (X : List Rat) (t : Rat) :
    linProd (x :: X) t =
      1 + t * eval (inner (x :: X)) t + t ^ (X.length + 1) * prod (x :: X) := by
  induction X generalizing x with
  | nil => simp [linProd, inner]; grind
  | cons y X ih =>
    have e : linProd (x :: y :: X) t = (1 + t * x) * linProd (y :: X) t := rfl
    rw [e, ih y]
    simp only [inner, eval_padd, eval_cons, eval_pscale, eval_append, eval_nil, length_inner_eq,
      List.length_cons, prod_cons, Rat.pow_succ]
    grind

/-- With equal lengths and equal products the constant and the top coefficients cancel.
What remains is `t` times a polynomial with at most `k - 1` coefficients. -/
theorem difference_factor (X Y : List Rat) (hlen : X.length = Y.length)
    (hprod : prod X = prod Y) :
    ∃ Q : List Rat, Q.length ≤ X.length - 1 ∧
      ∀ t, linProd X t - linProd Y t = t * eval Q t := by
  match X, Y with
  | [], [] => exact ⟨[], by simp, fun t => by simp; grind⟩
  | [], _ :: _ => simp at hlen
  | _ :: _, [] => simp at hlen
  | x :: X, y :: Y =>
    refine ⟨padd (inner (x :: X)) (pscale (-1) (inner (y :: Y))), ?_, fun t => ?_⟩
    · have hl : X.length = Y.length := by simpa using hlen
      exact length_padd_le (by simp [length_inner_eq]) (by simp [length_inner_eq, hl])
    · have hl : X.length = Y.length := by simpa using hlen
      rw [linProd_split, linProd_split, hprod, hl, eval_padd, eval_pscale]; grind

/-- For cycles of length `k` with equal products, balance at `k - 1` distinct nonzero
parameters gives balance at every parameter. -/
theorem tests_suffice (X Y : List Rat) (hlen : X.length = Y.length) (hprod : prod X = prod Y)
    (ts : List Rat) (hts : X.length ≤ ts.length + 1) (hd : ts.Nodup) (h0 : ∀ t ∈ ts, t ≠ 0)
    (h : ∀ t ∈ ts, linProd X t = linProd Y t) (t : Rat) : linProd X t = linProd Y t := by
  obtain ⟨Q, hQ, hf⟩ := difference_factor X Y hlen hprod
  have := eval_zero_of_roots Q ts (by omega) hd (fun r hr => by
    have h1 := hf r
    rw [h r hr] at h1
    have : r * eval Q r = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · exact absurd e (h0 r hr)
    · exact e) t
  have h2 := hf t
  rw [this] at h2; grind

/-- Two kernels on a cycle of length `k` give at most `k - 2` sign changes over positive
parameters. -/
theorem flips_le (X Y : List Rat) (hlen : X.length = Y.length) (hprod : prod X = prod Y)
    {t : Nat → Rat} {n : Nat}
    (h : Alternates id (fun t => linProd X t - linProd Y t) t n) (hn : 0 < n) :
    n + 2 ≤ X.length := by
  obtain ⟨Q, hQ, hf⟩ := difference_factor X Y hlen hprod
  have : Alternates id (eval Q) t n := by
    refine ⟨h.mem, h.lt, fun i hi => ?_⟩
    have a := h.flip i hi
    simp only [hf] at a
    have p := Rat.mul_pos (h.mem i (by omega)) (h.mem (i + 1) (by omega))
    simp only [id] at p
    have : 0 < (t i * t (i + 1)) * (-(eval Q (t i) * eval Q (t (i + 1)))) := by grind
    have := (Rat.mul_pos_iff_of_pos_left p).mp this
    grind
  have := flips_lt_length Q this hn
  omega

/-! ## Equality of all products forces equality of the factors -/

theorem prod_eq_zero {l : List Rat} (h : prod l = 0) : ∃ a ∈ l, a = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases Rat.mul_eq_zero.mp h with e | e
    · exact ⟨a, by simp, e⟩
    · obtain ⟨b, hb, e⟩ := ih e; exact ⟨b, by simp [hb], e⟩

/-- Agreement of two linear products at all positive parameters is agreement everywhere. -/
theorem linProd_extend (X Y : List Rat) (h : ∀ t, 0 < t → linProd X t = linProd Y t) (t : Rat) :
    linProd X t = linProd Y t := by
  let p := padd (linCoeffs X) (pscale (-1) (linCoeffs Y))
  have hp : ∀ s, eval p s = linProd X s - linProd Y s := fun s => by
    simp only [p, eval_padd, eval_pscale, eval_linCoeffs]; grind
  let rs := (List.range p.length).map fun i => ((i + 1 : Nat) : Rat)
  have := eval_zero_of_roots p rs (by simp [rs])
    (List.Pairwise.map _ (fun a b hab e => hab (by have := Rat.natCast_inj.mp e; omega))
      (List.nodup_range (n := p.length)))
    (fun r hr => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      rw [hp, h _ (Rat.natCast_pos.mpr (by omega))]; grind) t
  rw [hp] at this; grind

/-- Two lists of positive factors give equal products at all positive parameters exactly when
one is a rearrangement of the other. -/
theorem linProd_all_iff_perm (X Y : List Rat) (hX : ∀ x ∈ X, 0 < x) (hY : ∀ y ∈ Y, 0 < y) :
    (∀ t, 0 < t → linProd X t = linProd Y t) ↔ X.Perm Y := by
  constructor
  · intro h
    induction X generalizing Y with
    | nil =>
      cases Y with
      | nil => exact .refl _
      | cons y Y =>
        have h1 := h 1 (by decide)
        have hy := hY y (by simp)
        have big : ∀ l : List Rat, (∀ y ∈ l, 0 < y) → 1 ≤ linProd l 1 := by
          intro l hl
          induction l with
          | nil => simp [linProd]
          | cons a l ih =>
            have i1 := ih fun b hb => hl b (by simp [hb])
            have i2 := hl a (by simp)
            have := Rat.mul_le_mul_of_nonneg_left i1 (show 0 ≤ 1 + 1 * a by grind)
            have e : linProd (a :: l) 1 = (1 + 1 * a) * linProd l 1 := rfl
            rw [e]; grind
        have b := big Y fun b hb => hY b (by simp [hb])
        have := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ 1 + 1 * y by grind)
        have e : linProd (y :: Y) 1 = (1 + 1 * y) * linProd Y 1 := rfl
        have e0 : linProd [] 1 = 1 := rfl
        rw [e, e0] at h1; grind
    | cons x X ih =>
      have hx := hX x (by simp)
      have hall := linProd_extend _ _ h
      have hz : linProd Y (-x⁻¹) = 0 := by
        rw [← hall]
        have : linProd (x :: X) (-x⁻¹) = (1 + -x⁻¹ * x) * linProd X (-x⁻¹) := rfl
        rw [this]
        have := Rat.inv_mul_cancel x (by grind); grind
      obtain ⟨a, ha, e⟩ := prod_eq_zero hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      have hyx : y = x := by have := Rat.inv_mul_cancel x (by grind); grind
      subst hyx
      have pe := List.perm_cons_erase hy
      refine (List.Perm.cons y (ih (Y.erase y) (fun a ha => hX a (by simp [ha]))
        (fun a ha => hY a (List.mem_of_mem_erase ha)) fun t ht => ?_)).trans pe.symm
      have h1 := h t ht
      have h2 : linProd Y t = (1 + t * y) * linProd (Y.erase y) t := prod_perm (pe.map _)
      have h3 : linProd (y :: X) t = (1 + t * y) * linProd X t := rfl
      rw [h2, h3] at h1
      have hne : 1 + t * y ≠ 0 := by have := Rat.mul_pos ht hx; grind
      have : (1 + t * y) * (linProd X t - linProd (Y.erase y) t) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with e | e
      · exact absurd e hne
      · grind
  · exact fun h t _ => prod_perm (h.map _)

end GrandBraid
