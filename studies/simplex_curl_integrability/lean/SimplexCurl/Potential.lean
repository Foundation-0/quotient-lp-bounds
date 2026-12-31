import SimplexCurl.Curl

/-!
# Work around loops, and potentials

`work A p q` is the exact line integral of `x ↦ A x` along the straight segment from
`p` to `q`. The field is linear, so the midpoint value times the step is exact.
-/

namespace SimplexCurl

variable {n : Nat}

def work (A : Mat n) (p q : Vec n) : Rat :=
  sum fun i => (q i - p i) * apply A (fun j => (p j + q j) / 2) i

theorem bil_add_left (A : Mat n) (u v w : Vec n) :
    bil A (fun i => u i + v i) w = bil A u w + bil A v w := by
  simp only [bil_eq_sum_apply]; rw [← sum_add]; exact sum_congr fun i => by grind

theorem bil_smul_left (A : Mat n) (c : Rat) (u w : Vec n) :
    bil A (fun i => c * u i) w = c * bil A u w := by
  simp only [bil_eq_sum_apply]; rw [← sum_mul_left]; exact sum_congr fun i => by grind

theorem bil_transpose (A : Mat n) (u v : Vec n) : bil A u v = bil (fun i j => A j i) v u := by
  unfold bil; rw [sum_comm]; exact sum_congr fun i => sum_congr fun j => by grind

theorem bil_add_right (A : Mat n) (u v w : Vec n) :
    bil A w (fun i => u i + v i) = bil A w u + bil A w v := by
  rw [bil_transpose A w u, bil_transpose A w v, bil_transpose A w, bil_add_left]

theorem bil_smul_right (A : Mat n) (c : Rat) (u w : Vec n) :
    bil A w (fun i => c * u i) = c * bil A w u := by
  rw [bil_transpose A w u, bil_transpose A w, bil_smul_left]

theorem omega_eq (A : Mat n) (u v : Vec n) : Omega A u v = bil A u v - bil A v u := by
  rw [bil_transpose A v u]
  unfold Omega bil
  rw [← sum_sub]
  exact sum_congr fun i => by rw [← sum_sub]; exact sum_congr fun j => by unfold skew; grind

theorem omega_smul (A : Mat n) (c : Rat) (u v : Vec n) :
    Omega A (fun i => c * u i) (fun i => c * v i) = c * c * Omega A u v := by
  unfold Omega; rw [bil_smul_left, bil_smul_right]; grind

theorem work_eq (A : Mat n) (p q u : Vec n) (h : ∀ i, q i = p i + u i) :
    work A p q = bil A u p + bil A u u / 2 := by
  have hm : (fun j => (p j + q j) / 2) = fun j => p j + (1 / 2) * u j := by
    funext j; rw [h j]; grind
  have : work A p q = bil A u (fun j => p j + (1 / 2) * u j) := by
    unfold work; rw [bil_eq_sum_apply, hm]
    exact sum_congr fun i => by rw [h i]; grind
  rw [this, bil_add_right, bil_smul_right]; grind

/-- The total work around the rectangle with corner `p` and sides `u`, `v`. -/
def rectangleWork (A : Mat n) (p u v : Vec n) : Rat :=
  work A p (fun i => p i + u i) + work A (fun i => p i + u i) (fun i => p i + u i + v i) +
  work A (fun i => p i + u i + v i) (fun i => p i + v i) + work A (fun i => p i + v i) p

/-- Work around a rectangle does not depend on where the rectangle sits. -/
theorem rectangleWork_eq (A : Mat n) (p u v : Vec n) :
    rectangleWork A p u v = -Omega A u v := by
  unfold rectangleWork
  rw [work_eq A p _ u (fun _ => rfl), work_eq A (fun i => p i + u i) _ v (fun _ => rfl),
    work_eq A (fun i => p i + u i + v i) _ (fun i => (-1) * u i) (fun i => by grind),
    work_eq A (fun i => p i + v i) p (fun i => (-1) * v i) (fun i => by grind), omega_eq]
  simp only [bil_add_right, bil_smul_right, bil_smul_left]
  grind

/-- Work around the triangle `p → p + u → p + v → p` is half of that. -/
theorem triangleWork_eq (A : Mat n) (p u v : Vec n) :
    work A p (fun i => p i + u i) + work A (fun i => p i + u i) (fun i => p i + v i) +
      work A (fun i => p i + v i) p = -(Omega A u v) / 2 := by
  rw [work_eq A p _ u (fun _ => rfl),
    work_eq A (fun i => p i + u i) _ (fun i => v i + (-1) * u i) (fun i => by grind),
    work_eq A (fun i => p i + v i) p (fun i => (-1) * v i) (fun i => by grind), omega_eq]
  simp only [bil_add_right, bil_smul_right, bil_add_left, bil_smul_left]
  grind

/-- An explicit loop of size `s` whose work is a nonzero multiple of the curl. -/
theorem elementary_rectangleWork (A : Mat n) (p : Vec n) (s : Rat) (i j k : Fin n) :
    rectangleWork A p (fun l => s * diff i k l) (fun l => s * diff j k l) =
      -(s * s * curl A i j k) := by
  rw [rectangleWork_eq, omega_smul, omega_diff]

/-- `F` accounts for the work of the field on every segment inside the box of radius `r`
around `p`, among points with total mass one. -/
def IsPotentialNear (A : Mat n) (F : Vec n → Rat) (p : Vec n) (r : Rat) : Prop :=
  ∀ x y : Vec n, sum x = 1 → sum y = 1 →
    (∀ l, -r ≤ x l - p l ∧ x l - p l ≤ r) → (∀ l, -r ≤ y l - p l ∧ y l - p l ≤ r) →
    F y - F x = work A x y

/-- One nonzero triangle rules out a potential near every point, at every scale. -/
theorem no_potential_near (A : Mat n) (i j k : Fin n) (h : curl A i j k ≠ 0)
    (p : Vec n) (hp : sum p = 1) (r : Rat) (hr : 0 < r) :
    ¬ ∃ F, IsPotentialNear A F p r := by
  rintro ⟨F, hF⟩
  have key := elementary_rectangleWork A p (r / 2) i j k
  have tu : sum (fun l => r / 2 * diff i k l) = 0 := by rw [sum_mul_left, tangent_diff]; grind
  have tv : sum (fun l => r / 2 * diff j k l) = 0 := by rw [sum_mul_left, tangent_diff]; grind
  have b0 : ∀ l, -r ≤ p l - p l ∧ p l - p l ≤ r := fun l => by grind
  have b1 : ∀ l, -r ≤ (p l + r / 2 * diff i k l) - p l ∧ (p l + r / 2 * diff i k l) - p l ≤ r :=
    fun l => by unfold diff; split <;> split <;> grind
  have b2 : ∀ l, -r ≤ (p l + r / 2 * diff j k l) - p l ∧ (p l + r / 2 * diff j k l) - p l ≤ r :=
    fun l => by unfold diff; split <;> split <;> grind
  have b3 : ∀ l, -r ≤ (p l + r / 2 * diff i k l + r / 2 * diff j k l) - p l ∧
      (p l + r / 2 * diff i k l + r / 2 * diff j k l) - p l ≤ r :=
    fun l => by unfold diff; split <;> split <;> split <;> grind
  have s1 : sum (fun l => p l + r / 2 * diff i k l) = 1 := by rw [sum_add, tu, hp]; grind
  have s2 : sum (fun l => p l + r / 2 * diff j k l) = 1 := by rw [sum_add, tv, hp]; grind
  have s3 : sum (fun l => p l + r / 2 * diff i k l + r / 2 * diff j k l) = 1 := by
    rw [sum_add, s1, tv]; grind
  have e1 := hF _ _ hp s1 b0 b1
  have e2 := hF _ _ s1 s3 b1 b3
  have e3 := hF _ _ s3 s2 b3 b2
  have e4 := hF _ _ s2 hp b2 b0
  unfold rectangleWork at key
  have : r / 2 * (r / 2) * curl A i j k = 0 := by grind
  have hr2 : r / 2 * (r / 2) ≠ 0 := by
    have : r / 2 ≠ 0 := by grind
    grind
  grind

/-- With zero curl, an explicit quadratic potential works for all segments. -/
theorem potential_of_shift (S : Mat n) (hS : IsSymm S) (c : Vec n) (x y : Vec n)
    (hx : sum x = 1) (hy : sum y = 1) :
    (bil S y y / 2 + sum (fun i => c i * y i)) - (bil S x x / 2 + sum (fun i => c i * x i)) =
      work (fun i j => S i j + c i) x y := by
  have hu : ∀ i, y i = x i + (y i - x i) := fun i => by grind
  have hyx : y = fun i => x i + (y i - x i) := funext hu
  have expand : ∀ w : Vec n, bil (fun i j => S i j + c i) (fun i => y i - x i) w =
      bil S (fun i => y i - x i) w + (sum (fun i => c i * y i) - sum (fun i => c i * x i)) * sum w := by
    intro w
    rw [bil_eq_sum_apply, bil_eq_sum_apply, ← sum_sub, ← sum_mul_right, ← sum_add]
    refine sum_congr fun i => ?_
    have : apply (fun i j => S i j + c i) w i = apply S w i + c i * sum w := by
      unfold apply; rw [← sum_mul_left, ← sum_add]; exact sum_congr fun j => by grind
    rw [this]; grind
  have hd : sum (fun i => y i - x i) = 0 := by rw [sum_sub, hx, hy]; grind
  have sw : bil S x (fun i => y i - x i) = bil S (fun i => y i - x i) x := by
    rw [bil_transpose]
    have : (fun i j => S j i) = S := by funext i j; exact hS j i
    rw [this]
  have hyy : bil S y y = bil S x x + bil S x (fun i => y i - x i) +
      bil S (fun i => y i - x i) x + bil S (fun i => y i - x i) (fun i => y i - x i) := by
    conv => lhs; rw [hyx]
    rw [bil_add_left, bil_add_right, bil_add_right]; grind
  rw [work_eq _ x y _ hu, expand, expand, hx, hd, hyy, sw]
  grind

/-- A potential on the mass-one points exists exactly when every triangle curl is zero. -/
theorem zeroCurl_iff_potential (A : Mat n) :
    ZeroCurl A ↔ ∃ F : Vec n → Rat, ∀ x y, sum x = 1 → sum y = 1 → F y - F x = work A x y := by
  constructor
  · intro h
    obtain ⟨S, c, hS, hA⟩ := (zeroCurl_iff_rowShift A).1 h
    have : A = fun i j => S i j + c i := by funext i j; exact hA i j
    subst this
    exact ⟨_, fun x y hx hy => potential_of_shift S hS c x y hx hy⟩
  · rintro ⟨F, hF⟩ i j k
    apply Classical.byContradiction
    intro hne
    refine no_potential_near A i j k hne (fun l => if l = i then 1 else 0) (sum_pick i fun _ => 1)
      1 (by decide) ⟨F, fun x y hx hy _ _ => hF x y hx hy⟩

end SimplexCurl
