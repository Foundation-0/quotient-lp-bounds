import SimplexCurl.ThreeSite

/-!
# Three sites: rotation and growth

With three sites the tangent space is a plane. `project` removes the average, which
returns a vector to that plane.
-/

namespace SimplexCurl

/-- Replace the nine entries of `A` by plain variables, which keeps kernel checking fast. -/
local macro "entries " A:ident : tactic => `(tactic|
  (generalize $A 0 0 = a00 at *; generalize $A 0 1 = a01 at *; generalize $A 0 2 = a02 at *
   generalize $A 1 0 = a10 at *; generalize $A 1 1 = a11 at *; generalize $A 1 2 = a12 at *
   generalize $A 2 0 = a20 at *; generalize $A 2 1 = a21 at *; generalize $A 2 2 = a22 at *))

/-! ## The skew part is a rotation of the plane -/

/-- Remove the average, so the entries sum to zero. -/
def project (v : Vec 3) : Vec 3 := fun i => v i - sum v / 3

theorem tangent_project (v : Vec 3) : Tangent (project v) := by
  unfold Tangent; rw [sum3]; unfold project; rw [sum3]; grind

/-- The skew half of a matrix. -/
def skewHalf (A : Mat 3) : Mat 3 := fun i j => (A i j - A j i) / 2

/-- The action of a matrix on the plane of tangent vectors. -/
def act (A : Mat 3) (v : Vec 3) : Vec 3 := project (apply A v)

def dot (u v : Vec 3) : Rat := sum fun i => u i * v i

/-- Closed form: the skew half acts as a fixed quarter turn scaled by the curl. -/
theorem act_skewHalf (A : Mat 3) (v : Vec 3) (hv : Tangent v) :
    act (skewHalf A) v 0 = curl A 0 1 2 / 6 * (v 1 - v 2) ∧
    act (skewHalf A) v 1 = curl A 0 1 2 / 6 * (v 2 - v 0) ∧
    act (skewHalf A) v 2 = curl A 0 1 2 / 6 * (v 0 - v 1) := by
  have hv' : v 0 + v 1 + v 2 = 0 := by rw [← sum3]; exact hv
  have hv0 : v 0 = -v 1 - v 2 := by grind
  unfold act project
  simp only [sum3, apply, skewHalf, curl]
  rw [hv0]
  entries A
  generalize v 1 = x; generalize v 2 = y
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Applying the rotation twice multiplies by minus one twelfth of the squared curl. -/
theorem act_skewHalf_sq (A : Mat 3) (v : Vec 3) (hv : Tangent v) (i : Fin 3) :
    act (skewHalf A) (act (skewHalf A) v) i = -(1 / 12) * curl A 0 1 2 ^ 2 * v i := by
  have hv' : v 0 + v 1 + v 2 = 0 := by rw [← sum3]; exact hv
  obtain ⟨a0, a1, a2⟩ := act_skewHalf A v hv
  obtain ⟨b0, b1, b2⟩ := act_skewHalf A (act (skewHalf A) v) (tangent_project _)
  rw [a1, a2] at b0; rw [a2, a0] at b1; rw [a0, a1] at b2
  rcases fin3 i with e | e | e <;> subst e
  · rw [b0]; grind
  · rw [b1]; grind
  · rw [b2]; grind

/-- The projection cannot be dropped: here the curl is zero but the plain square is not. -/
theorem unprojected_square_fails :
    ∃ (K : Mat 3) (v : Vec 3), (∀ i j, K i j = -K j i) ∧ Tangent v ∧ curl K 0 1 2 = 0 ∧
      apply K (apply K v) 0 ≠ 0 := by
  refine ⟨fun i j => (j.val : Rat) - (i.val : Rat), diff 0 1, fun i j => by grind,
    tangent_diff 0 1, by decide +kernel, by decide +kernel⟩

/-- The rotation does no work on the vector it turns. -/
theorem dot_act_skewHalf (A : Mat 3) (v : Vec 3) (hv : Tangent v) :
    dot v (act (skewHalf A) v) = 0 := by
  obtain ⟨a0, a1, a2⟩ := act_skewHalf A v hv
  unfold dot; rw [sum3, a0, a1, a2]; grind

/-! ## Exact growth of a finite step -/

/-- One explicit step of size `h` along the field, keeping the total mass. -/
def step (A : Mat 3) (h : Rat) (v : Vec 3) : Vec 3 := fun i => v i + h * act A v i

/-- Uniform damping `m` plus curl: the squared length changes by an exact factor. -/
theorem step_length (A : Mat 3) (m : Rat)
    (hA : ∀ i j, A i j + A j i = if i = j then -(2 * m) else 0) (h : Rat) (v : Vec 3)
    (hv : Tangent v) :
    dot (step A h v) (step A h v) =
      ((1 - h * m) ^ 2 + h ^ 2 * curl A 0 1 2 ^ 2 / 12) * dot v v := by
  have hv' : v 0 + v 1 + v 2 = 0 := by rw [← sum3]; exact hv
  have e : ∀ i, act A v i = -m * v i + act (skewHalf A) v i := by
    have h00 := hA 0 0; have h11 := hA 1 1; have h22 := hA 2 2
    have h01 := hA 0 1; have h02 := hA 0 2; have h12 := hA 1 2
    simp at h00 h11 h22 h01 h02 h12
    have hv0 : v 0 = -v 1 - v 2 := by grind
    intro i
    unfold act project
    simp only [sum3, apply, skewHalf]
    rcases fin3 i with e | e | e <;> subst e <;> rw [hv0] <;> clear hv hv' hv0 <;>
      entries A <;> generalize v 1 = x <;> generalize v 2 = y <;> grind
  obtain ⟨a0, a1, a2⟩ := act_skewHalf A v hv
  unfold dot step
  rw [sum3, sum3, e 0, e 1, e 2, a0, a1, a2]
  generalize curl A 0 1 2 = w
  have hv0 : v 0 = -v 1 - v 2 := by grind
  rw [hv0]; clear hv hv' hv0 a0 a1 a2 e hA
  generalize v 1 = x; generalize v 2 = y; grind

theorem dot_self_pos (v : Vec 3) (h : ∃ i, v i ≠ 0) : 0 < dot v v := by
  have sq : ∀ x : Rat, 0 ≤ x * x := fun x => by
    by_cases hx : 0 ≤ x
    · exact Rat.mul_nonneg hx hx
    · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind
  have h0 := sq (v 0); have h1 := sq (v 1); have h2 := sq (v 2)
  unfold dot; rw [sum3]
  apply Classical.byContradiction
  intro hn
  obtain ⟨i, hi⟩ := h
  have : v i * v i = 0 := by rcases fin3 i with e | e | e <;> subst e <;> grind
  rcases Rat.mul_eq_zero.mp this with h | h <;> exact hi h

/-- A finite step moves away from balance exactly when the curl beats the damping. -/
theorem step_grows_iff (A : Mat 3) (m : Rat)
    (hA : ∀ i j, A i j + A j i = if i = j then -(2 * m) else 0) (h : Rat) (hh : 0 < h)
    (v : Vec 3) (hv : Tangent v) (hne : ∃ i, v i ≠ 0) :
    dot v v < dot (step A h v) (step A h v) ↔
      12 * (2 * m - h * m ^ 2) < h * curl A 0 1 2 ^ 2 := by
  rw [step_length A m hA h v hv]
  have hp := dot_self_pos v hne
  generalize dot v v = q at *
  generalize curl A 0 1 2 = w
  have f : ((1 - h * m) ^ 2 + h ^ 2 * w ^ 2 / 12) * q - q =
      (h * q / 12) * (h * w ^ 2 - 12 * (2 * m - h * m ^ 2)) := by grind
  have g : 0 < h * q / 12 := by have := Rat.mul_pos hh hp; grind
  constructor
  · intro H
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_nonneg (Rat.le_of_lt g)
      (show 0 ≤ 12 * (2 * m - h * m ^ 2) - h * w ^ 2 by grind)
    grind
  · intro H
    have := Rat.mul_pos g (show 0 < h * w ^ 2 - 12 * (2 * m - h * m ^ 2) by grind)
    grind

/-! ## When a general three-site field turns -/

/-- Trace of the action on the plane. -/
def planeTrace (A : Mat 3) : Rat :=
  A 0 0 + A 1 1 + A 2 2 - (sum fun i => sum fun j => A i j) / 3

/-- Determinant of the action on the plane. -/
def planeDet (A : Mat 3) : Rat :=
  let u := diff (0 : Fin 3) 2
  let v := diff (1 : Fin 3) 2
  (bil A u u * bil A v v - bil A u v * bil A v u) / 3

/-- How unevenly the symmetric part stretches the plane. Zero for uniform damping. -/
def stretchGap (A : Mat 3) : Rat :=
  ((A 0 0 + A 1 1 - A 0 1 - A 1 0) / 2 -
    (A 0 0 + A 1 1 + A 0 1 + A 1 0 + 4 * A 2 2 - 2 * (A 0 2 + A 2 0 + A 1 2 + A 2 1)) / 6) ^ 2 +
  (A 0 0 - A 1 1 - (A 0 2 + A 2 0) + (A 1 2 + A 2 1)) ^ 2 / 3

theorem planeDet_eq (A : Mat 3) :
    planeDet A = ((A 0 0 - A 0 2 - A 2 0 + A 2 2) * (A 1 1 - A 1 2 - A 2 1 + A 2 2) -
      (A 0 1 - A 0 2 - A 2 1 + A 2 2) * (A 1 0 - A 1 2 - A 2 0 + A 2 2)) / 3 := by
  unfold planeDet; simp only [bil_diff]

/-- The discriminant splits into stretch minus rotation. -/
theorem discriminant_split (A : Mat 3) :
    planeTrace A ^ 2 - 4 * planeDet A = stretchGap A - curl A 0 1 2 ^ 2 / 3 := by
  rw [planeDet_eq]; unfold planeTrace stretchGap curl
  simp only [sum3]; entries A; grind

/-- The action written in the two free coordinates `v 1` and `v 2`. -/
theorem act_coordinates (A : Mat 3) :
    ∃ p q r s : Rat, planeTrace A = p + s ∧ planeDet A = p * s - q * r ∧
      ∀ v, Tangent v → act A v 0 = -(p * v 1 + q * v 2) - (r * v 1 + s * v 2) ∧
        act A v 1 = p * v 1 + q * v 2 ∧ act A v 2 = r * v 1 + s * v 2 := by
  let g : Fin 3 → Fin 3 → Rat := fun i j =>
    A i j - A i 0 - (A 0 j + A 1 j + A 2 j - A 0 0 - A 1 0 - A 2 0) / 3
  refine ⟨g 1 1, g 1 2, g 2 1, g 2 2, ?_, ?_, fun v hv => ?_⟩
  · unfold planeTrace; simp only [sum3, g]; grind
  · rw [planeDet_eq]; simp only [g]; entries A; grind
  · have hv0 : v 0 = -v 1 - v 2 := by
      have : v 0 + v 1 + v 2 = 0 := by rw [← sum3]; exact hv
      grind
    unfold act project
    simp only [sum3, apply, g]; rw [hv0]; clear hv hv0
    entries A
    generalize v 1 = x; generalize v 2 = y
    refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The action satisfies its own quadratic equation on the plane. -/
theorem act_quadratic (A : Mat 3) (v : Vec 3) (hv : Tangent v) (i : Fin 3) :
    act A (act A v) i - planeTrace A * act A v i + planeDet A * v i = 0 := by
  have hv0 : v 0 = -v 1 - v 2 := by
    have : v 0 + v 1 + v 2 = 0 := by rw [← sum3]; exact hv
    grind
  obtain ⟨p, q, r, s, ht, hd, h⟩ := act_coordinates A
  obtain ⟨a0, a1, a2⟩ := h v hv
  obtain ⟨b0, b1, b2⟩ := h (act A v) (tangent_project _)
  rw [a1, a2] at b0 b1 b2
  rw [ht, hd]
  rcases fin3 i with e | e | e <;> subst e
  · rw [b0, a0, hv0]; grind
  · rw [b1, a1]; grind
  · rw [b2, a2]; grind

theorem act_smul (A : Mat 3) (c : Rat) (v : Vec 3) (i : Fin 3) :
    act A (fun i => c * v i) i = c * act A v i := by
  have h : ∀ i, apply A (fun i => c * v i) i = c * apply A v i := fun i => by
    unfold apply; rw [← sum_mul_left]; exact sum_congr fun j => by grind
  unfold act project
  rw [h, sum_congr h, sum_mul_left]; grind

/-- When the curl beats the stretch, no tangent direction is preserved. -/
theorem no_fixed_direction (A : Mat 3) (hc : 3 * stretchGap A < curl A 0 1 2 ^ 2) (v : Vec 3)
    (hv : Tangent v) (hne : ∃ i, v i ≠ 0) (c : Rat) : ¬ ∀ i, act A v i = c * v i := by
  intro h
  obtain ⟨i, hi⟩ := hne
  have q := act_quadratic A v hv i
  have hh : act A v = fun i => c * v i := funext h
  have lin := act_smul A c v i
  rw [hh, lin, h i] at q
  have : v i * (c * c - planeTrace A * c + planeDet A) = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with e | e
  · exact hi e
  · have d := discriminant_split A
    have sq : 0 ≤ (2 * c - planeTrace A) * (2 * c - planeTrace A) := by
      generalize 2 * c - planeTrace A = x
      by_cases hx : 0 ≤ x
      · exact Rat.mul_nonneg hx hx
      · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind
    grind

end SimplexCurl
