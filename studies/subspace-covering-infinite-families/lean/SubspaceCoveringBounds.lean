import Init

/- Lean 4 v4.37.1. Status compiled_verified. Lean 4.37.1, leanchecker --fresh RC=0.
   Interfaces use finite incidence counts. The geometric counts and the
   distance-distribution inequalities are specified in the proof notes. -/
namespace SubspaceCoveringBounds
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Elementary list-sum lemmas.
section Sums
variable {X Y : Type}

def total (s : List X) (f : X → Int) : Int := (s.map f).sum

@[simp] theorem total_nil (f : X → Int) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : X) (s : List X) (f : X → Int) :
    total (x :: s) f = f x + total s f := rfl

theorem total_congr {s : List X} {f g : X → Int}
    (h : ∀ x ∈ s, f x = g x) : total s f = total s g := by
  exact congrArg List.sum (List.map_congr_left h)

theorem total_le {s : List X} {f g : X → Int}
    (h : ∀ x ∈ s, f x ≤ g x) : total s f ≤ total s g := by
  induction s with
  | nil => exact Int.le_refl _
  | cons x s ih =>
    exact Int.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem total_add (s : List X) (f g : X → Int) :
    total s (fun x => f x + g x) = total s f + total s g := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [total_cons, ih]; omega

theorem total_mul (s : List X) (a : Int) (f : X → Int) :
    total s (fun x => a * f x) = a * total s f := by
  induction s with
  | nil => simp
  | cons x s ih => simp only [total_cons, ih, Int.mul_add]

theorem total_const (s : List X) (a : Int) :
    total s (fun _ => a) = (s.length : Int) * a := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [total_cons, ih, List.length_cons, Int.natCast_add_one, Int.add_mul, Int.one_mul]
    omega

theorem total_nonneg {s : List X} {f : X → Int} (h : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ total s f := by
  have e := total_le (s := s) (f := fun _ => 0) h
  simpa only [total_const, Int.mul_zero] using e

theorem total_comm (s : List X) (t : List Y) (f : X → Y → Int) :
    total s (fun x => total t (f x)) = total t (fun y => total s (fun x => f x y)) := by
  induction s with
  | nil => simp only [total_nil, total_const, Int.mul_zero]
  | cons x s ih => simp only [total_cons, total_add, ih]

-- Rows are words and columns are points. V = [k], A is a quotient bound.
theorem johnson (words : List X) (points : List Y) (inc : X → Y → Int) (V A : Int)
    (hV : ∀ u ∈ words, total points (inc u) = V)
    (hA : ∀ p ∈ points, total words (fun u => inc u p) ≤ A) :
    V * (words.length : Int) ≤ (points.length : Int) * A := by
  have lo := total_le (s := words) (f := fun _ => V)
    (g := fun u => total points (inc u)) (fun u hu => Int.le_of_eq (hV u hu).symm)
  have hi := total_le (s := points) (f := fun p => total words (fun u => inc u p))
    (g := fun _ => A) hA
  rw [total_const, total_comm words points inc, Int.mul_comm] at lo
  rw [total_const] at hi
  exact Int.le_trans lo hi
end Sums

theorem neighboring (x : Int) : 0 ≤ x * (x-1) := by
  by_cases h : x ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem lattice (z u T : Int) (hz : ∃ i : Int, z = u + T*i) :
    u*(T-u) ≤ z*z + (T-2*u)*z := by
  obtain ⟨i, rfl⟩ := hz
  have t := Int.mul_nonneg (Int.sq_nonneg T) (neighboring (i+1))
  have e : (u+T*i)*(u+T*i)+(T-2*u)*(u+T*i) =
      u*(T-u)+T^2*((i+1)*(i+1-1)) := by grobner
  rw [e]
  omega

theorem conditionalVariance (zs : List Int) (u T C : Int)
    (nonempty : 0 < (zs.length : Int)) (center : total zs id = 0)
    (residue : ∀ z ∈ zs, ∃ i : Int, z = u + T*i)
    (cov : total zs (fun z => z*z) ≤ (zs.length : Int)*C) :
    u*(T-u) ≤ C := by
  have t := total_le (s := zs) (f := fun _ => u*(T-u))
    (g := fun z => z*z+(T-2*u)*id z) (fun z hz => lattice z u T (residue z hz))
  rw [total_const, total_add, total_mul zs (T-2*u) id, center, Int.mul_zero, Int.add_zero] at t
  exact Int.le_of_mul_le_mul_left (Int.le_trans t cov) nonempty

theorem maximumDeficit (zs : List Int) (u T q m D V : Int)
    (size : 0 < (zs.length : Int)) (center : total zs id = 0)
    (residue : ∀ z ∈ zs, ∃ i : Int, z = u + T*i)
    (cov : total zs (fun z => z*z) ≤ (zs.length : Int)*((q-1)*m*(D-m*V)))
    (gap : (q-1)*m*(D-m*V) < u*(T-u)) : False :=
  Int.not_le_of_gt gap (conditionalVariance zs u T _ size center residue cov)


-- The diagonal of the conditional covariance expansion can be bounded
-- by the residual mass times its largest allowed multiplicity.
theorem covarianceBound (rs : List Int) (q m R : Int) (hq : 1 ≤ q)
    (rangeH : ∀ r ∈ rs, 0 ≤ r ∧ r ≤ m) (mass : total rs id = R) :
    (q-1)*total rs (fun r => r*r) ≤ (q-1)*m*R := by
  have t := total_le (s := rs) (f := fun r => r*r) (g := fun r => m*id r)
    (fun r hr => Int.mul_le_mul_of_nonneg_right (rangeH r hr).2 (rangeH r hr).1)
  rw [total_mul rs m id, mass] at t
  rw [Int.mul_assoc (q-1) m R]
  exact Int.mul_le_mul_of_nonneg_left t (by omega)

theorem conditionalExclusion (zs rs : List Int) (q m D V u T cross : Int)
    (hq : 1 ≤ q) (size : 0 < (zs.length : Int)) (center : total zs id = 0)
    (residue : ∀ z ∈ zs, ∃ i : Int, z = u+T*i)
    (rangeH : ∀ r ∈ rs, 0 ≤ r ∧ r ≤ m) (mass : total rs id = D-m*V)
    (offDiagonal : cross ≤ 0)
    (expansion : total zs (fun z => z*z) =
      (zs.length : Int)*((q-1)*total rs (fun r => r*r)) + cross)
    (gap : (q-1)*m*(D-m*V) < u*(T-u)) : False := by
  refine maximumDeficit zs u T q m D V size center residue ?_ gap
  have t := Int.mul_le_mul_of_nonneg_left (covarianceBound rs q m _ hq rangeH mass)
    (show 0 ≤ (zs.length : Int) by omega)
  omega

-- After conditioning on x, retain the covariance from its uncovered lines.
theorem localCubic (q T a r Q C : Int) (hq : 2 ≤ q) (hr : 1 ≤ r)
    (h : (a+r)*(T-a-r) ≤ (q-1)*(Q-r*r)-C) :
    r*C + (a*(T-a))*r + (T-2*a+(q-2))*(r*r) ≤ ((q-1)*Q)*r := by
  have h1 := Int.mul_nonneg (by omega : 0 ≤ r)
    (Int.sub_nonneg_of_le h)
  have h2 := Int.mul_nonneg (by omega : 0 ≤ q-2)
    (Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ r) (by omega : 0 ≤ r))
      (by omega : 0 ≤ r-1))
  have e : ((q-1)*Q)*r - (r*C + a*(T-a)*r + (T-2*a+(q-2))*(r*r)) =
      r*((q-1)*(Q-r*r)-C-(a+r)*(T-a-r))+(q-2)*(r*r*(r-1)) := by grobner
  have p := Int.add_nonneg h1 h2
  rw [← e] at p
  omega

theorem cubicUncovered {α : Type} (xs : List α) (r C : α → Int)
    (q T a Q D : Int) (hq : 2 ≤ q) (hr : ∀ x ∈ xs, 1 ≤ r x)
    (mass : total xs r = D) (squares : total xs (fun x => r x*r x) = Q)
    (h : ∀ x ∈ xs, (a+r x)*(T-a-r x) ≤ (q-1)*(Q-r x*r x)-C x) :
    total xs (fun x => r x*C x) ≤ ((q-1)*D-(T-2*a)-(q-2))*Q-a*(T-a)*D := by
  have t := total_le (s := xs)
    (f := fun x => r x*C x + a*(T-a)*r x + (T-2*a+(q-2))*(r x*r x))
    (g := fun x => ((q-1)*Q)*r x)
    (fun x hx => localCubic q T a (r x) Q (C x) hq (hr x hx) (h x hx))
  rw [total_add, total_add, total_mul xs (a*(T-a)) r,
      total_mul xs (T-2*a+(q-2)) (fun x => r x*r x), total_mul xs ((q-1)*Q) r,
      mass, squares] at t
  have e : ((q-1)*D-(T-2*a)-(q-2))*Q-a*(T-a)*D =
      ((q-1)*Q)*D-a*(T-a)*D-(T-2*a+(q-2))*Q := by grobner
  rw [e]
  omega

theorem lineSum (L P B S Q c D q count : Int) (hL : 0 ≤ L)
    (bound : P ≤ B*Q-c*D) (inc : S=L*Q) (lines : (q+1)*count=L*D) :
    L*P-B*S+(q+1)*c*count ≤ 0 := by
  have t := Int.mul_le_mul_of_nonneg_left bound hL
  have e : L*P-B*S+(q+1)*c*count = L*P-L*(B*Q-c*D) := by
    rw [inc, show (q+1)*c*count = c*((q+1)*count) by grobner, lines]
    grobner
  rw [e]
  omega

-- B counts words contained in a section. F and S are factorial moments.
theorem sectionMoment (bs : List Int) (b F S : Int)
    (mom1 : total bs id = S) (mom2 : total bs (fun z => z*(z-1)) = F) :
    0 ≤ F-2*b*S+b*(b+1)*(bs.length : Int) := by
  have t : 0 ≤ total bs (fun z => z*(z-1)+(-2*b)*id z + b*(b+1)) := by
    apply total_nonneg
    intro z _
    change 0 ≤ z*(z-1)+(-2*b)*z+b*(b+1)
    rw [show z*(z-1)+(-2*b)*z+b*(b+1) = (z-b)*(z-b-1) by grobner]
    exact neighboring (z-b)
  rw [total_add, total_add, total_mul bs (-2*b) id, total_const, mom1, mom2] at t
  rw [show F-2*b*S+b*(b+1)*(bs.length : Int) =
    F+(-2*b)*S+(bs.length : Int)*(b*(b+1)) by grobner]
  exact t

theorem squareBound (w m D Q : Int) (hw : 0 ≤ w)
    (h : Q ≤ D + m*(D-1-w*m)) : 0 ≤ 4*w*D+(D-1)^2-4*w*Q := by
  have p := Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 4) hw)
    (Int.sub_nonneg_of_le h)
  rw [show 4*w*D+(D-1)^2-4*w*Q =
    4*w*(D+m*(D-1-w*m)-Q)+(D-1-2*w*m)^2 by grobner]
  exact Int.add_nonneg p (Int.sq_nonneg _)

namespace Universal

-- Vector dimensions 10 and 4. The section consists of disjoint 3-spaces.
def points10 (q : Int) : Int :=
  1 + q + q^2 + q^3 + q^4 + q^5 + q^6 + q^7 + q^8 + q^9

def points4 (q : Int) : Int := 1 + q + q^2 + q^3

def sectionCap (q : Int) : Int := 1 + q^3 + q^6

def kk (q : Int) : Int :=
  q^12 + q^9 + q^8 + q^6 + q^5 + q^4 + 1

def bound (q : Int) : Int := kk q - 2*q^4*(q-1) + 1

def deficit (q m : Int) : Int := points10 q * sectionCap q - m * points4 q

def scale (q : Int) : Int := 4 * (q + q^2 + q^3)

def gaussian10 (q : Int) : Int :=
  (1 + q^2 + q^4 + q^6 + q^8) *
    (1 + q + q^2 + q^3 + q^4 + q^5 + q^6 + q^7 + q^8)

def gaussian6 (q : Int) : Int :=
  (1 + q^2 + q^4) * (1 + q + q^2 + q^3 + q^4)

def joint (q m Q : Int) : Int :=
  points10 q * sectionCap q * (sectionCap q - 1) -
    (2 * sectionCap q - 1) * deficit q m + Q

-- Ordered pair counts in codimension two, with b = q^4 + q.
def moment (q m Q : Int) : Int :=
  m * (m - 1) + (q^2 + q) * joint q m Q -
    2 * (q^4 + q) * m * gaussian6 q +
    (q^4 + q) * (q^4 + q + 1) * gaussian10 q

def slack (q m Q : Int) : Int :=
  scale q * deficit q m + (deficit q m - 1)^2 - scale q * Q

private def horner (x : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + x * horner x cs

private theorem horner_nonneg {x : Int} (hx : 0 ≤ x) (cs : List Int)
    (hc : cs.all (fun c => decide (0 ≤ c)) = true) : 0 ≤ horner x cs := by
  induction cs with
  | nil => exact Int.le_refl 0
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true_iff] at hc
    exact Int.add_nonneg (of_decide_eq_true hc.1) (Int.mul_nonneg hx (ih hc.2))

private def tailM : List Int :=
  [2203686, 3997485, 4405590, 3284106, 1743839, 676117,
   192804, 40123, 5941, 594, 36, 1]

private def tailGap : List Int :=
  [65507325, 282166301, 640437077, 925107057, 932046557,
   689531931, 386159463, 166593727, 55813915, 14523355,
   2911788, 441828, 49128, 3780, 180, 4]

set_option maxHeartbeats 4000000 in
private theorem trial_identity (q : Int) :
    bound q + 1 = 558417 + (q-3) * horner (q-3) tailM := by
  simp only [bound, kk, tailM, horner]
  grobner

set_option maxHeartbeats 8000000 in
private theorem gap_identity (q Q : Int) :
    scale q * moment q (bound q + 1) Q + (q^2 + q) * slack q (bound q + 1) Q =
    -(4581252 + (q-3) * horner (q-3) tailGap) := by
  simp only [scale, moment, joint, slack, deficit, bound, kk,
    gaussian6, gaussian10, points10, points4, sectionCap, tailGap, horner]
  grobner

theorem impossible (q Q : Int) (hq : 3 ≤ q)
    (hMoment : 0 ≤ moment q (bound q + 1) Q)
    (hSquare : 0 ≤ slack q (bound q + 1) Q) : False := by
  have hn : 0 ≤ q := Int.le_trans (by decide : (0 : Int) ≤ 3) hq
  have hx := Int.sub_nonneg_of_le hq
  have hs : 0 ≤ scale q := Int.mul_nonneg (by decide : (0 : Int) ≤ 4)
    (Int.add_nonneg (Int.add_nonneg hn (Int.pow_nonneg hn)) (Int.pow_nonneg hn))
  have hc : 0 ≤ q^2 + q := Int.add_nonneg (Int.pow_nonneg hn) hn
  have pos : 0 < 4581252 + (q-3) * horner (q-3) tailGap :=
    Int.add_pos_of_pos_of_nonneg (by decide)
      (Int.mul_nonneg hx (horner_nonneg hx tailGap (by decide)))
  have h := Int.add_nonneg (Int.mul_nonneg hs hMoment) (Int.mul_nonneg hc hSquare)
  rw [gap_identity q Q] at h
  exact Int.not_le_of_gt (Int.neg_neg_of_pos pos) h

-- A code of larger size can be trimmed. The premises express the two
-- counting inequalities for every positive trial cardinality up to size.
theorem ceiling (q size : Int) (hq : 3 ≤ q)
    (trim : ∀ m : Int, 0 < m → m ≤ size →
      ∃ Q : Int, 0 ≤ moment q m Q ∧ 0 ≤ slack q m Q) :
    size ≤ bound q := by
  have hx := Int.sub_nonneg_of_le hq
  have hm : 0 < bound q + 1 := by
    rw [trial_identity]
    exact Int.add_pos_of_pos_of_nonneg (by decide)
      (Int.mul_nonneg hx (horner_nonneg hx tailM (by decide)))
  apply Int.le_of_not_gt
  intro h
  obtain ⟨Q, hmom, hsq⟩ := trim (bound q + 1) hm (Int.lt_iff_add_one_le.mp h)
  exact impossible q Q hq hmom hsq

end Universal


-- Incidence input for the universal q-bound, before the two moment inequalities.
namespace Incidence
open Universal

structure Trial (q M : Int) where
  positive : List Int
  m : Int
  hm : 0 ≤ m
  bounds : ∀ r ∈ positive, 1 ≤ r ∧ r ≤ m
  mass : total positive id = deficit q M
  star : 1+(q+q^2+q^3)*m ≤ (positive.length : Int)
  sections : List Int
  size : (sections.length : Int) = gaussian10 q
  first : total sections id = M*gaussian6 q
  second : total sections (fun x => x*(x-1)) =
    M*(M-1)+(q^2+q)*joint q M (total positive (fun r => r*r))

theorem supportCap (xs : List Int) (m D w : Int) (hm : 0 ≤ m)
    (bounds : ∀ r ∈ xs, 1 ≤ r ∧ r ≤ m) (mass : total xs id = D)
    (star : 1+w*m ≤ (xs.length : Int)) :
    total xs (fun r => r*r) ≤ D+m*(D-1-w*m) := by
  have t := total_le (s := xs) (f := fun r => r*r) (g := fun r => (m+1)*id r+(-m)) (by
    intro r hr
    obtain ⟨a,b⟩ := bounds r hr
    have p := Int.mul_nonneg (Int.sub_nonneg_of_le a) (Int.sub_nonneg_of_le b)
    change r*r ≤ (m+1)*r+(-m)
    rw [show (m+1)*r+(-m) = r*r+(r-1)*(m-r) by grobner]
    omega)
  rw [total_add, total_mul xs (m+1) id, total_const, mass] at t
  have e := Int.mul_le_mul_of_nonneg_left star hm
  have h : D+m*(D-1-w*m) = (m+1)*D-m*(1+w*m) := by grobner
  rw [h]
  rw [show (xs.length : Int)*(-m) = -(m*(xs.length : Int)) by grobner] at t
  omega

theorem ceiling (q size : Int) (hq : 3 ≤ q)
    (trim : ∀ M : Int, 0 < M → M ≤ size → Nonempty (Trial q M)) : size ≤ bound q := by
  apply Universal.ceiling q size hq
  intro M hM hsize
  obtain ⟨t⟩ := trim M hM hsize
  refine ⟨total t.positive (fun r => r*r), ?_, ?_⟩
  · have h := sectionMoment t.sections (q^4+q) _ _ t.first t.second
    rw [t.size] at h
    unfold moment
    rw [show 2*(q^4+q)*M*gaussian6 q = 2*(q^4+q)*(M*gaussian6 q) by grobner]
    exact h
  · have hn : 0 ≤ q := by omega
    have hw := Int.add_nonneg (Int.add_nonneg hn (Int.sq_nonneg q))
      (Int.pow_nonneg hn : 0 ≤ q^3)
    exact squareBound _ _ _ _ hw (supportCap _ _ _ _ t.hm t.bounds t.mass t.star)

end Incidence

theorem strictKK (q : Int) (hq : 3 ≤ q) : Universal.bound q < Universal.kk q := by
  have hp : 0 < q^4 := Int.pow_pos (by omega)
  have h := Int.mul_pos hp (show 0 < q-1 by omega)
  unfold Universal.bound
  rw [Int.mul_assoc 2 (q^4) (q-1)]
  omega

namespace Finite
open Universal

def residueMass (w D m : Int) := D-1-w*m
def degree (w D m : Int) := m * residueMass w D m
def upperPairs (w D m Y : Int) :=
  residueMass w D m * (residueMass w D m + 1) - Y
def spread (q D m Y : Int) := (q+1)*Y-D*(m-1)
def jensen (q L w D Y m : Int) :=
  L*Y*spread q D m Y-D*upperPairs w D m Y
def corner (q L w D Y m : Int) :=
  2*(m-1)*L*spread q D m Y-(q+1)*upperPairs w D m Y

-- Counts after trimming to M. Y=Q-D, m is the maximum point deficit.
structure Counts (q M : Int) where
  m : Int
  Y : Int
  maximum : 1 ≤ m
  even : ∃ z : Int, Y=2*z
  sections : 0 ≤ moment q M (deficit q M + Y)
  support : Y ≤ degree (points4 q-1) (deficit q M) m
  lines : jensen q (1+q+q^2) (points4 q-1) (deficit q M) Y m ≤ 0
  pairs : corner q (1+q+q^2) (points4 q-1) (deficit q M) Y m ≤ 0

private theorem inRange (w D Y l u : Int) (hw : 0 ≤ w)
    (left : degree w D (l-1) < Y) (right : degree w D (u+1) < Y)
    (ls : 2*w*(l-1) ≤ D-1) (rs : D-1 ≤ 2*w*(u+1))
    (m : Int) (hm : Y ≤ degree w D m) : l ≤ m ∧ m ≤ u := by
  constructor
  · by_cases h : l ≤ m
    · exact h
    have e := Int.mul_le_mul_of_nonneg_left (show m ≤ l-1 by omega) hw
    have hh : 0 ≤ D-1-2*w*(l-1) := by omega
    have k := Int.mul_nonneg (by omega : 0 ≤ l-1-m) (Int.add_nonneg hh (Int.sub_nonneg_of_le e))
    have t : degree w D (l-1) - degree w D m =
        (l-1-m)*((D-1-2*w*(l-1))+(w*(l-1)-w*m)) := by unfold degree residueMass; grobner
    rw [← t] at k
    omega
  · by_cases h : m ≤ u
    · exact h
    have e := Int.mul_le_mul_of_nonneg_left (show u+1 ≤ m by omega) hw
    have hh : 0 ≤ 2*w*(u+1)-(D-1) := by omega
    have k := Int.mul_nonneg (by omega : 0 ≤ m-(u+1)) (Int.add_nonneg hh (Int.sub_nonneg_of_le e))
    have t : degree w D (u+1) - degree w D m =
        (m-(u+1))*((2*w*(u+1)-(D-1))+(w*m-w*(u+1))) := by unfold degree residueMass; grobner
    rw [← t] at k
    omega

private theorem chord (f : Int → Int) (a b m C : Int)
    (ha : 0 < f a) (hb : 0 < f b) (hc : 0 ≤ C)
    (he : (b-a)*f m = (b-m)*f a + (m-a)*f b + (b-a)*C*(m-a)*(b-m))
    (lo : a ≤ m) (hi : m ≤ b) : 0 < f m := by
  by_cases h : a=m
  · exact h ▸ ha
  have p := Int.mul_nonneg (by omega : 0 ≤ b-m) (by omega : 0 ≤ f a)
  have r := Int.mul_pos (by omega : 0 < m-a) hb
  have t := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
    (by omega : 0 ≤ b-a) hc) (by omega : 0 ≤ m-a)) (by omega : 0 ≤ b-m)
  by_cases z : 0 < f m
  · exact z
  have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ b-a) (by omega : f m ≤ 0)
  omega

def valid (q M y l s u : Int) : Prop :=
  2 ≤ q ∧ 0 ≤ y ∧ 0 < deficit q M ∧ 0 ≤ points4 q-1 ∧
  0 ≤ 1+q+q^2 ∧ moment q M (deficit q M + (y-2)) < 0 ∧
  degree (points4 q-1) (deficit q M) (l-1) < y ∧
  degree (points4 q-1) (deficit q M) (u+1) < y ∧
  2*(points4 q-1)*(l-1) ≤ deficit q M-1 ∧
  deficit q M-1 ≤ 2*(points4 q-1)*(u+1) ∧
  0 ≤ spread q (deficit q M) u y ∧
  0 < jensen q (1+q+q^2) (points4 q-1) (deficit q M) y l ∧
  0 < jensen q (1+q+q^2) (points4 q-1) (deficit q M) y s ∧
  0 < corner q (1+q+q^2) (points4 q-1) (deficit q M) y s ∧
  0 < corner q (1+q+q^2) (points4 q-1) (deficit q M) y u ∧
  (∃ z : Int, y = 2*z)

private theorem cut (q L w D Y m y l s u : Int)
    (hq : 0 ≤ q+1) (hL : 0 ≤ L) (hD : 0 ≤ D) (hm : 1 ≤ m)
    (hy : 0 ≤ y) (hle : y ≤ Y) (hl : l ≤ m) (hu : m ≤ u)
    (hs : 0 ≤ spread q D u y)
    (j1 : 0 < jensen q L w D y l) (j2 : 0 < jensen q L w D y s)
    (c1 : 0 < corner q L w D y s) (c2 : 0 < corner q L w D y u)
    (hj : jensen q L w D Y m ≤ 0) (hc : corner q L w D Y m ≤ 0) : False := by
  have p : 0 ≤ spread q D m y := by
    have := Int.mul_le_mul_of_nonneg_left (show m-1 ≤ u-1 by omega) hD
    unfold spread at hs ⊢
    omega
  have r : spread q D m y ≤ spread q D m Y := by
    have := Int.mul_le_mul_of_nonneg_left hle hq
    unfold spread
    omega
  have e : upperPairs w D m Y ≤ upperPairs w D m y := by
    unfold upperPairs
    omega
  by_cases mid : m ≤ s
  · have z := chord (jensen q L w D y) l s m (D*w^2) j1 j2
      (Int.mul_nonneg hD (Int.sq_nonneg w))
      (by unfold jensen upperPairs residueMass spread; grobner) hl mid
    have a := Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left hle hL) r p
      (Int.mul_nonneg hL (Int.le_trans hy hle))
    have b := Int.mul_le_mul_of_nonneg_left e hD
    unfold jensen at z hj
    omega
  · have v := Int.mul_nonneg (by decide : (0:Int) ≤ 2) hL
    have z := chord (corner q L w D y) s u m (2*L*D+(q+1)*w^2) c1 c2
      (Int.add_nonneg (Int.mul_nonneg v hD) (Int.mul_nonneg hq (Int.sq_nonneg w)))
      (by unfold corner upperPairs residueMass spread; grobner) (by omega) hu
    have a := Int.mul_le_mul_of_nonneg_left r
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 2) (by omega : 0 ≤ m-1)) hL)
    have b := Int.mul_le_mul_of_nonneg_left e hq
    unfold corner at z hc
    omega

theorem eliminate (q M y l s u : Int) (ok : valid q M y l s u) (d : Counts q M) : False := by
  obtain ⟨hq,hy,hD,hw,hL,hneg,h1,h2,h3,h4,h5,h6,h7,h8,h9,z,hz⟩ := ok
  have hle : y ≤ d.Y := by
    by_cases h : y ≤ d.Y
    · exact h
    obtain ⟨v,hv⟩ := d.even
    have a : 0 ≤ q^2+q := Int.add_nonneg (Int.sq_nonneg q) (by omega)
    have b := Int.mul_nonneg a (show 0 ≤ y-2-d.Y by omega)
    have e : moment q M (deficit q M + (y-2)) =
        moment q M (deficit q M + d.Y) + (q^2+q)*(y-2-d.Y) := by
      unfold moment joint
      grobner
    rw [e] at hneg
    exact False.elim (Int.not_le_of_gt hneg (Int.add_nonneg d.sections b))
  have t := inRange _ _ _ _ _ hw h1 h2 h3 h4 d.m (Int.le_trans hle d.support)
  exact cut q _ _ _ d.Y d.m y l s u (by omega) hL (by omega) d.maximum hy hle
    t.1 t.2 h5 h6 h7 h8 h9 d.lines d.pairs

def Compatible (q size : Int) : Prop :=
  ∀ M : Int, 0 < M → M ≤ size → Nonempty (Counts q M)

theorem ceiling (q M y l s u size : Int) (ok : valid q M y l s u) (pos : 0 < M)
    (trim : Compatible q size) : size ≤ M-1 := by
  by_cases h : M ≤ size
  · obtain ⟨d⟩ := trim M pos h
    exact False.elim (eliminate q M y l s u ok d)
  · omega

theorem A2_10_6_4 (size : Int) (trim : Compatible 2 size) : size ≤ 4945 := by
  have h : valid 2 4946 3970 13 17 21 := by
    unfold valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨1985, ?_⟩⟩ <;> decide +kernel
  exact ceiling 2 4946 3970 13 17 21 size h (by decide) trim

theorem A3_10_6_4 (size : Int) (trim : Compatible 3 size) : size ≤ 558370 := by
  have h : valid 3 558371 1055628 95 190 285 := by
    unfold valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨527814, ?_⟩⟩ <;> decide +kernel
  exact ceiling 3 558371 1055628 95 190 285 size h (by decide) trim

theorem A4_10_6_4 (size : Int) (trim : Compatible 4 size) : size ≤ 17108359 := by
  have h : valid 4 17108360 50572054 389 970 1551 := by
    unfold valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨25286027, ?_⟩⟩ <;> decide +kernel
  exact ceiling 4 17108360 50572054 389 970 1551 size h (by decide) trim

theorem A5_10_6_4 (size : Int) (trim : Compatible 5 size) : size ≤ 246497039 := by
  have h : valid 5 246497040 983399998 1127 3379 5632 := by
    unfold valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨491699999, ?_⟩⟩ <;> decide +kernel
  exact ceiling 5 246497040 983399998 1127 3379 5632 size h (by decide) trim

theorem A7_10_6_4 (size : Int) (trim : Compatible 7 size) : size ≤ 13887498824 := by
  have h : valid 7 13887498825 83563593552 5470 21879 38288 := by
    unfold valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨41781796776, ?_⟩⟩ <;> decide +kernel
  exact ceiling 7 13887498825 83563593552 5470 21879 38288 size h (by decide) trim

theorem A8_10_6_4 (size : Int) (trim : Compatible 8 size) : size ≤ 68870679280 := by
  have h : valid 8 68870679281 483661960410 10175 45786 81397 := by
    unfold valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨241830980205, ?_⟩⟩ <;> decide +kernel
  exact ceiling 8 68870679281 483661960410 10175 45786 81397 size h (by decide) trim

theorem A9_10_6_4 (size : Int) (trim : Compatible 9 size) : size ≤ 282860425468 := by
  have h : valid 9 282860425469 2270212324866 17550 87748 157947 := by
    unfold valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨1135106162433, ?_⟩⟩ <;> decide +kernel
  exact ceiling 9 282860425469 2270212324866 17550 87748 157947 size h (by decide) trim

theorem A11_10_6_4 (size : Int) (trim : Compatible 11 size) : size ≤ 3141002100017 := by
  have h : valid 11 3141002100018 31499467019160 44242 265451 486660 := by
    unfold valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨15749733509580, ?_⟩⟩ <;> decide +kernel
  exact ceiling 11 3141002100018 31499467019160 44242 265451 486660 size h (by decide) trim

theorem A13_10_6_4 (size : Int) (trim : Compatible 13 size) : size ≤ 23309509246794 := by
  have h : valid 13 23309509246795 280383745251854 95216 666508 1237801 := by
    unfold valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨140191872625927, ?_⟩⟩ <;> decide +kernel
  exact ceiling 13 23309509246795 280383745251854 95216 666508 1237801 size h (by decide) trim

theorem A16_10_6_4 (size : Int) (trim : Compatible 16 size) : size ≤ 281548004864181 := by
  have h : valid 16 281548004864182 4230977437289594 246048 2091404 3936760 := by
    unfold valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨2115488718644797, ?_⟩⟩ <;> decide +kernel
  exact ceiling 16 281548004864182 4230977437289594 246048 2091404 3936760 size h (by decide) trim

end Finite

namespace Cover

-- k two-sets cover w positions, a four-sets supply at least p free incidences.
-- J counts disjoint ordered two-sets. U charges the exceptional roots.
structure Root27 (k a Y J U : Int) where
  w : Int
  copies : Int
  cover : 1 ≤ k
  occupied : 2 ≤ w
  unionBound : w ≤ 2*k
  nonneg : 0 ≤ a ∧ 0 ≤ Y ∧ 0 ≤ J ∧ 0 ≤ U
  demand : 27-w ≤ 3*copies
  supply : (28-w)*copies ≤ 4*a
  disjoint : w = 2*k → k*a - (4*a-(28-w)*copies) ≤ Y
  ordered : w = 2*k → k*(k-1) ≤ J
  charge : k=2 → w=4 → a=48 → U=4

theorem disjointSupports (k a Y cap p bad : Int)
    (hcap : 0 ≤ cap) (intersection : k*a-Y ≤ cap*bad)
    (incidences : bad ≤ 4*a-p) : k*a-cap*(4*a-p) ≤ Y := by
  have := Int.mul_le_mul_of_nonneg_left incidences hcap
  omega

private theorem demandBound (w d v t : Int) (hw : w ≤ 28-v)
    (hd : 27-w ≤ 3*d) (hn : 0 ≤ v) (ht : 0 ≤ t) (h : 3*t ≤ v+1) :
    v*t ≤ (28-w)*d := by
  exact Int.mul_le_mul (by omega) (by omega) ht (by omega)

theorem local27 (k a Y J U : Int) (r : Root27 k a Y J U) :
    99999993 ≤ 14285993*k + 1447127*a + 5851*Y + 5201*J + 348455*U := by
  obtain ⟨w,d,hk,h2,hw,⟨ha,hy,hj,hu⟩,hd,hp,disj,ord,charge⟩ := r
  by_cases h : k ≥ 7
  · omega
  by_cases h1 : k=1
  · subst k
    have p := demandBound w d 26 9 (by omega) hd (by decide) (by decide) (by decide)
    have := disj (by omega)
    omega
  by_cases hh : k=2
  · subst k
    by_cases g : w=4
    · have p := demandBound w d 24 8 (by omega) hd (by decide) (by decide) (by decide)
      have x := disj (by omega)
      have y := ord (by omega)
      have z := charge rfl g
      omega
    · have p := demandBound w d 25 8 (by omega) hd (by decide) (by decide) (by decide)
      omega
  by_cases h3 : k=3
  · subst k
    by_cases g : w=6
    · have p := demandBound w d 22 7 (by omega) hd (by decide) (by decide) (by decide)
      have x := disj (by omega)
      have y := ord (by omega)
      omega
    · have p := demandBound w d 23 8 (by omega) hd (by decide) (by decide) (by decide)
      omega
  by_cases h4 : k=4
  · have p := demandBound w d 20 7 (by omega) hd (by decide) (by decide) (by decide)
    omega
  by_cases h5 : k=5
  · have p := demandBound w d 18 6 (by omega) hd (by decide) (by decide) (by decide)
    omega
  have p := demandBound w d 16 5 (by omega) hd (by decide) (by decide) (by decide)
  omega

theorem tightCharge (U odd M : Int) (inc : U ≤ 3*odd) (vol : odd ≤ 28*M) :
    U ≤ 84*M := by omega

-- Sum over noncenters. The two disjoint counts may be extended to all roots.
structure ParityCounts (M x2 x4 x6 : Int) where
  roots : List (Int × Int × Int × Int × Int)
  localData : ∀ r ∈ roots, Root27 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
  count : (roots.length : Int) = 134217728-M
  two : total roots (fun r => r.1) = 378*M-x2
  four : total roots (fun r => r.2.1) = 20475*M-x4
  six : total roots (fun r => r.2.2.1) ≤ 15*x6
  doubleTwo : total roots (fun r => r.2.2.2.1) ≤ 6*x4
  odd : Int
  incidences : total roots (fun r => r.2.2.2.2) ≤ 3*odd
  volume : odd ≤ 28*M

theorem parityRow (M x2 x4 x6 : Int) (d : ParityCounts M x2 x4 x6) :
    0 ≤ 35159300892*M-14285993*x2-1415921*x4+87765*x6-99999993*134217728 := by
  have h := total_le (s := d.roots) (f := fun _ => 99999993)
    (g := fun r => 14285993*r.1 + 1447127*r.2.1 + 5851*r.2.2.1 +
      5201*r.2.2.2.1 + 348455*r.2.2.2.2)
    (fun r hr => local27 _ _ _ _ _ (d.localData r hr))
  simp only [total_const, total_add, total_mul, d.count, d.two, d.four] at h
  have a := d.six
  have b := d.doubleTwo
  have c := tightCharge _ _ _ d.incidences d.volume
  omega

theorem local48 (k a w J : Int) (hk : 1 ≤ k) (hw : w ≤ k)
    (hp : 3*(8-w) ≤ 2*a) (ha : 0 ≤ a) (hj : 0 ≤ J)
    (h2 : k*(k-3) ≤ J) (h3 : k*(k-1)-3*(k-w) ≤ J) :
    374 ≤ (32+2*k)*a+25*J := by
  by_cases large : 6 ≤ k
  · have t := Int.mul_le_mul large (show 3 ≤ k-3 by omega) (by decide) (by omega)
    have := Int.mul_nonneg (show 0 ≤ 32+2*k by omega) ha
    omega
  have casesK : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl
  · -- k = 1
    have hw1 : w ≤ 1 := hw
    by_cases h0 : w ≤ 0
    · have ha' : 12 ≤ a := by omega
      omega
    · have hw_eq : w = 1 := by omega
      subst hw_eq
      have ha' : 11 ≤ a := by omega
      omega
  · -- k = 2
    by_cases h0 : w ≤ 0
    · have ha' : 12 ≤ a := by omega
      omega
    · by_cases h1 : w ≤ 1
      · have hw_eq : w = 1 := by omega
        subst hw_eq
        have ha' : 11 ≤ a := by omega
        omega
      · have hw_eq : w = 2 := by omega
        subst hw_eq
        have ha' : 9 ≤ a := by omega
        have hJ : 2 ≤ J := by omega
        omega
  · -- k = 3
    by_cases h0 : w ≤ 0
    · have ha' : 12 ≤ a := by omega
      omega
    · by_cases h1 : w ≤ 1
      · have hw_eq : w = 1 := by omega
        subst hw_eq
        have ha' : 11 ≤ a := by omega
        omega
      · by_cases h2' : w ≤ 2
        · have hw_eq : w = 2 := by omega
          subst hw_eq
          have ha' : 9 ≤ a := by omega
          have hJ : 3 ≤ J := by omega
          omega
        · have hw_eq : w = 3 := by omega
          subst hw_eq
          have ha' : 8 ≤ a := by omega
          have hJ : 6 ≤ J := by omega
          omega
  · -- k = 4
    by_cases h0 : w ≤ 0
    · have ha' : 12 ≤ a := by omega
      omega
    · by_cases h1 : w ≤ 1
      · have hw_eq : w = 1 := by omega
        subst hw_eq
        have ha' : 11 ≤ a := by omega
        omega
      · by_cases h2' : w ≤ 2
        · have hw_eq : w = 2 := by omega
          subst hw_eq
          have ha' : 9 ≤ a := by omega
          have hJ : 6 ≤ J := by omega
          omega
        · by_cases h3' : w ≤ 3
          · have hw_eq : w = 3 := by omega
            subst hw_eq
            have ha' : 8 ≤ a := by omega
            have hJ : 9 ≤ J := by omega
            omega
          · have hw_eq : w = 4 := by omega
            subst hw_eq
            have ha' : 6 ≤ a := by omega
            have hJ : 12 ≤ J := by omega
            omega
  · -- k = 5
    by_cases h0 : w ≤ 0
    · have ha' : 12 ≤ a := by omega
      omega
    · by_cases h1 : w ≤ 1
      · have hw_eq : w = 1 := by omega
        subst hw_eq
        have ha' : 11 ≤ a := by omega
        omega
      · by_cases h2' : w ≤ 2
        · have hw_eq : w = 2 := by omega
          subst hw_eq
          have ha' : 9 ≤ a := by omega
          have hJ : 11 ≤ J := by omega
          omega
        · by_cases h3' : w ≤ 3
          · have hw_eq : w = 3 := by omega
            subst hw_eq
            have ha' : 8 ≤ a := by omega
            have hJ : 14 ≤ J := by omega
            omega
          · by_cases h4' : w ≤ 4
            · have hw_eq : w = 4 := by omega
              subst hw_eq
              have ha' : 6 ≤ a := by omega
              have hJ : 17 ≤ J := by omega
              omega
            · have hw_eq : w = 5 := by omega
              subst hw_eq
              have ha' : 5 ≤ a := by omega
              have hJ : 20 ≤ J := by omega
              omega

theorem local410 (k a : Int) (hk : 1 ≤ k) (hl : k ≤ 30)
    (hp : 3*(10-k) ≤ 2*a) (ha : 0 ≤ a) :
    9997 ≤ 1219*k+(620+7*k)*a-24*k*(k-1) := by
  by_cases big : 11 ≤ k
  · have t := Int.mul_nonneg (show 0 ≤ k-11 by omega) (show 0 ≤ 30-k by omega)
    have e : 1219*k+(620+7*k)*a-24*k*(k-1) =
        24*((k-11)*(30-k)) + 259*k + 7920 + (620+7*k)*a := by grobner
    have := Int.mul_nonneg (show 0 ≤ 620+7*k by omega) ha
    rw [e]
    omega
  have casesK : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

-- A positive rational combination, multiplied through by a common denominator.
-- f 0 counts centers, f (n+1) counts all words, the other entries count
-- ordered pairs of centers by distance. All rows are integer vectors.
abbrev Term := Int × List Int

def dot : List Int → (Nat → Int) → Int
  | [], _ => 0
  | c::cs, f => c*f 0 + dot cs (fun j => f (j+1))

def axpy (a : Int) : List Int → List Int → List Int
  | [], ys => ys
  | x::xs, [] => a*x :: axpy a xs []
  | x::xs, y::ys => (a*x+y) :: axpy a xs ys

def combine : List Term → List Int
  | [] => []
  | (a,row)::rest => axpy a row (combine rest)

theorem dot_axpy (a : Int) (xs ys : List Int) (f : Nat → Int) :
    dot (axpy a xs ys) f = a*dot xs f + dot ys f := by
  induction xs generalizing ys f with
  | nil => simp [axpy,dot]
  | cons x xs ih =>
    cases ys <;> simp only [axpy,dot,ih] <;> grobner

def Feasible (ts : List Term) (f : Nat → Int) : Prop :=
  ∀ t ∈ ts, 0 ≤ dot t.2 f

theorem dualCertificate (ts : List Term) (f : Nat → Int)
    (weights : ts.all (fun t => decide (0 ≤ t.1)) = true)
    (rows : Feasible ts f) : 0 ≤ dot (combine ts) f := by
  induction ts with
  | nil => exact Int.le_refl 0
  | cons t ts ih =>
    obtain ⟨a,v⟩ := t
    rw [List.all_cons, Bool.and_eq_true_iff] at weights
    have p : 0 ≤ a := of_decide_eq_true weights.1
    have r : 0 ≤ dot v f := rows (a,v) (by simp)
    have h := ih weights.2 (fun t ht => rows t (by simp [ht]))
    rw [combine, dot_axpy]
    exact Int.add_nonneg (Int.mul_nonneg p r) h

def rows27 : List Term := [
  (786432, [35159300892, -14285993, -14285993, -1415921, -1415921, 87765, 87765, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -99999993]),
  (45462270, [27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 1, -1, -3, -5, -7, -9, -11, -13, -15, -17, -19, -21, -23, -25, -27, 0]),
  (42595280, [351, 299, 251, 207, 167, 131, 99, 71, 47, 27, 11, -1, -9, -13, -13, -9, -1, 11, 27, 47, 71, 99, 131, 167, 207, 251, 299, 351, 0]),
  (52220175, [2925, 2275, 1725, 1267, 893, 595, 365, 195, 77, 3, -35, -45, -35, -13, 13, 35, 45, 35, -3, -77, -195, -365, -595, -893, -1267, -1725, -2275, -2925, 0]),
  (35386848, [17550, 12350, 8350, 5358, 3198, 1710, 750, 190, -82, -162, -130, -50, 30, 78, 78, 30, -50, -130, -162, -82, 190, 750, 1710, 3198, 5358, 8350, 12350, 17550, 0]),
  (32911875, [80730, 50830, 30130, 16422, 7866, 2958, 498, -442, -550, -306, -14, 166, 186, 78, -78, -186, -166, 14, 306, 550, 442, -498, -2958, -7866, -16422, -30130, -50830, -80730, 0]),
  (17377470, [296010, 164450, 83490, 36938, 12650, 1826, -1630, -1686, -694, 162, 482, 330, -22, -286, -286, -22, 330, 482, 162, -694, -1686, -1630, 1826, 12650, 36938, 83490, 164450, 296010, 0]),
  (13779105, [888030, 427570, 179630, 59202, 9614, -4862, -5058, -1742, 638, 1170, 526, -286, -594, -286, 286, 594, 286, -526, -1170, -638, 1742, 5058, 4862, -9614, -59202, -179630, -427570, -888030, 0]),
  (4680800, [2220075, 904475, 297275, 58443, -10373, -15125, -5205, 1595, 2699, 891, -805, -1045, -165, 715, 715, -165, -1045, -805, 891, 2699, 1595, -5205, -15125, -10373, 58443, 297275, 904475, 2220075, 0]),
  (3177093, [4686825, 1562275, 360525, 4807, -43263, -17765, 2565, 6175, 1881, -1709, -1795, 55, 1265, 715, -715, -1265, -55, 1795, 1709, -1881, -6175, -2565, 17765, 43263, -4807, -360525, -1562275, -4686825, 0]),
  (573398, [20058300, -742900, -742900, 89148, 89148, -19380, -19380, 6460, 6460, -3060, -3060, 1980, 1980, -1716, -1716, 1980, 1980, -3060, -3060, 6460, 6460, -19380, -19380, 89148, 89148, -742900, -742900, 20058300, 0]),
  (3177093, [2220075, -904475, 297275, -58443, -10373, 15125, -5205, -1595, 2699, -891, -805, 1045, -165, -715, 715, 165, -1045, 805, 891, -2699, 1595, 5205, -15125, 10373, 58443, -297275, 904475, -2220075, 0]),
  (4680800, [888030, -427570, 179630, -59202, 9614, 4862, -5058, 1742, 638, -1170, 526, 286, -594, 286, 286, -594, 286, 526, -1170, 638, 1742, -5058, 4862, 9614, -59202, 179630, -427570, 888030, 0]),
  (13779105, [296010, -164450, 83490, -36938, 12650, -1826, -1630, 1686, -694, -162, 482, -330, -22, 286, -286, 22, 330, -482, 162, 694, -1686, 1630, 1826, -12650, 36938, -83490, 164450, -296010, 0]),
  (17377470, [80730, -50830, 30130, -16422, 7866, -2958, 498, 442, -550, 306, -14, -166, 186, -78, -78, 186, -166, -14, 306, -550, 442, 498, -2958, 7866, -16422, 30130, -50830, 80730, 0]),
  (32911875, [17550, -12350, 8350, -5358, 3198, -1710, 750, -190, -82, 162, -130, 50, 30, -78, 78, -30, -50, 130, -162, 82, 190, -750, 1710, -3198, 5358, -8350, 12350, -17550, 0]),
  (35386848, [2925, -2275, 1725, -1267, 893, -595, 365, -195, 77, -3, -35, 45, -35, 13, 13, -35, 45, -35, -3, 77, -195, 365, -595, 893, -1267, 1725, -2275, 2925, 0]),
  (52220175, [351, -299, 251, -207, 167, -131, 99, -71, 47, -27, 11, 1, -9, 13, -13, 9, -1, -11, 27, -47, 71, -99, 131, -167, 207, -251, 299, -351, 0]),
  (42595280, [27, -25, 23, -21, 19, -17, 15, -13, 11, -9, 7, -5, 3, -1, -1, 3, -5, 7, -9, 11, -13, 15, -17, 19, -21, 23, -25, 27, 0]),
  (45462270, [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0]),
  (25427968, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (25427968, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (5391322972160, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (2937235701760, [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0]),
  (16515072, [24703, -11, -11, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -70])]

set_option maxHeartbeats 16000000 in
theorem K2_27_2 (f : Nat → Int) (volume : f 28 = 134217728)
    (rows : Feasible rows27 f) : 380750 ≤ f 0 := by
  have a := dualCertificate rows27 f (by decide +kernel) rows
  have key : combine rows27 = [27722873097420800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -78644350550016] := by decide +kernel
  rw [key] at a
  simp only [dot, Int.zero_mul, Int.zero_add, Int.add_zero] at a
  change 0 ≤ 27722873097420800 * f 0 + (-78644350550016) * f 28 at a
  omega

def rows48 : List Term := [
  (512, [8438, 42, 26, 6, 0, 0, 0, 0, 0, -374]),
  (15, [24, 20, 16, 12, 8, 4, 0, -4, -8, 0]),
  (20, [252, 168, 100, 48, 12, -8, -12, 0, 28, 0]),
  (18, [1512, 756, 288, 44, -40, -28, 16, 28, -56, 0]),
  (12, [5670, 1890, 270, -150, -74, 50, 30, -70, 70, 0]),
  (5, [13608, 2268, -432, -252, 120, 44, -96, 84, -56, 0]),
  (8, [6561, -2187, 729, -243, 81, -27, 9, -3, 1, 0]),
  (27648, [313, -2, -1, 0, 0, 0, 0, 0, 0, -13])]

set_option maxHeartbeats 16000000 in
theorem K4_8_1 (f : Nat → Int) (volume : f 9 = 65536)
    (rows : Feasible rows48 f) : 2737 ≤ f 0 := by
  have a := dualCertificate rows48 f (by decide +kernel) rows
  have key : combine rows48 = [13195264, 0, 0, 0, 0, 0, 0, 0, 0, -550912] := by decide +kernel
  rw [key] at a
  simp only [dot, Int.zero_mul, Int.zero_add, Int.add_zero] at a
  change 0 ≤ 13195264 * f 0 + (-550912) * f 9 at a
  omega

def rows410 : List Term := [
  (14270464, [297667, -382, -640, 21, 0, 0, 0, 0, 0, 0, 0, -9997]),
  (683109, [30, 26, 22, 18, 14, 10, 6, 2, -2, -6, -10, 0]),
  (919230, [405, 297, 205, 129, 69, 25, -3, -15, -11, 9, 45, 0]),
  (862590, [3240, 1944, 1032, 440, 104, -40, -56, -8, 40, 24, -120, 0]),
  (644760, [17010, 7938, 2898, 546, -206, -190, 18, 98, -14, -126, 210, 0]),
  (374655, [61236, 20412, 3780, -756, -684, 92, 228, -84, -140, 252, -252, 0]),
  (138534, [153090, 30618, -1134, -2646, 162, 570, -206, -182, 322, -294, 210, 0]),
  (156825, [196830, -39366, 4374, 1458, -1458, 810, -378, 162, -66, 26, -10, 0]),
  (466110, [59049, -19683, 6561, -2187, 729, -243, 81, -27, 9, -3, 1, 0]),
  (154107904, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (7733248, [-24300, 216, 151, 36, 12, 0, 0, 0, 0, 0, 0, 405])]

set_option maxHeartbeats 16000000 in
theorem K4_10_1 (f : Nat → Int) (volume : f 11 = 1048576)
    (rows : Feasible rows410 f) : 35031 ≤ f 0 := by
  have a := dualCertificate rows410 f (by decide +kernel) rows
  have key : combine rows410 = [4176624959488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -139529863168] := by decide +kernel
  rw [key] at a
  simp only [dot, Int.zero_mul, Int.zero_add, Int.add_zero] at a
  change 0 ≤ 4176624959488 * f 0 + (-139529863168) * f 11 at a
  omega

private theorem addFirst (head : Term) (rest : List Term) (f : Nat → Int)
    (first : 0 ≤ dot head.2 f) (tail : Feasible rest f) : Feasible (head::rest) f := by
  intro v hv
  rcases List.mem_cons.mp hv with h | h
  · subst v
    exact first
  · exact tail v h

theorem binary27 (f : Nat → Int) (vol : f 28 = 134217728)
    (d : ParityCounts (f 0) (f 1+f 2) (f 3+f 4) (f 5+f 6))
    (other : Feasible rows27.tail f) : 380750 ≤ f 0 := by
  apply K2_27_2 f vol
  unfold rows27
  refine addFirst _ _ _ ?_ other
  have t := parityRow _ _ _ _ d
  simp only [dot, Int.zero_mul, Int.zero_add, Int.add_zero, Nat.reduceAdd]
  omega

theorem baselineCorollary (f : Nat → Int) (vol : f 28 = 134217728)
    (d : ParityCounts (f 0) (f 1+f 2) (f 3+f 4) (f 5+f 6))
    (other : Feasible rows27.tail f) : 380673 ≤ f 0 := by
  have := binary27 f vol d other
  omega

structure Q8 (f : Nat → Int) where
  roots : List (Int × Int × Int × Int)
  count : (roots.length : Int) = 65536-f 0
  facts : ∀ r ∈ roots, 1 ≤ r.1 ∧ r.2.2.1 ≤ r.1 ∧
    3*(8-r.2.2.1) ≤ 2*r.2.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2.2 ∧
    r.1*(r.1-3) ≤ r.2.2.2 ∧ r.1*(r.1-1)-3*(r.1-r.2.2.1) ≤ r.2.2.2
  second : total roots (fun r => r.2.1) = 252*f 0-f 2
  mixed : total roots (fun r => r.1*r.2.1) ≤ 21*f 1+4*f 2+3*f 3
  distinct : total roots (fun r => r.2.2.2) ≤ 2*f 2

theorem quaternary8 (f : Nat → Int) (vol : f 9 = 65536)
    (d : Q8 f) (other : Feasible rows48.tail f) : 2737 ≤ f 0 := by
  have h := total_le (s := d.roots) (f := fun _ => 374)
    (g := fun r => 32*r.2.1+2*(r.1*r.2.1)+25*r.2.2.2) (by
      intro r hr
      obtain ⟨a,b,c,e,g,i,j⟩ := d.facts r hr
      have t := local48 _ _ _ _ a b c e g i j
      rw [Int.add_mul, Int.mul_assoc 2] at t
      exact t)
  rw [total_const, total_add, total_add, total_mul d.roots 32, total_mul d.roots 2,
      total_mul d.roots 25, d.second, d.count] at h
  have := d.mixed
  have j := d.distinct
  apply K4_8_1 f vol
  unfold rows48
  refine addFirst _ _ _ ?_ other
  simp only [dot, Int.zero_mul, Int.zero_add, Int.add_zero, Nat.reduceAdd]
  omega

structure Q10 (f : Nat → Int) where
  roots : List (Int × Int)
  count : (roots.length : Int) = 1048576-f 0
  facts : ∀ r ∈ roots, 1 ≤ r.1 ∧ r.1 ≤ 30 ∧ 3*(10-r.1) ≤ 2*r.2 ∧ 0 ≤ r.2
  first : total roots (fun r => r.1) = 30*f 0-f 1
  second : total roots (fun r => r.2) = 405*f 0-f 2
  mixed : total roots (fun r => r.1*r.2) ≤ 27*f 1+4*f 2+3*f 3
  shared : 2*f 1+2*f 2-29*f 1 ≤ total roots (fun r => r.1*(r.1-1))

theorem quaternary10 (f : Nat → Int) (vol : f 11 = 1048576)
    (d : Q10 f) (other : Feasible rows410.tail f) : 35031 ≤ f 0 := by
  have h := total_le (s := d.roots) (f := fun _ => 9997)
    (g := fun r => 1219*r.1+620*r.2+7*(r.1*r.2)+(-24)*(r.1*(r.1-1))) (by
      intro r hr
      obtain ⟨a,b,c,e⟩ := d.facts r hr
      have t := local410 _ _ a b c e
      rw [show 1219*r.1+620*r.2+7*(r.1*r.2)+(-24)*(r.1*(r.1-1)) =
        1219*r.1+(620+7*r.1)*r.2-24*r.1*(r.1-1) by grobner]
      exact t)
  rw [total_const, total_add, total_add, total_add, total_mul d.roots 1219,
      total_mul d.roots 620, total_mul d.roots 7, total_mul d.roots (-24),
      d.first, d.second, d.count] at h
  have := d.mixed
  have j := d.shared
  apply K4_10_1 f vol
  unfold rows410
  refine addFirst _ _ _ ?_ other
  simp only [dot, Int.zero_mul, Int.zero_add, Int.add_zero, Nat.reduceAdd]
  omega

end Cover
end SubspaceCoveringBounds
