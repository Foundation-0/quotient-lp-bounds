import HallGrassmannian.RankOneOddsWall
import HallGrassmannian.HallRouting

/-!
# Weak Hall, dual certificates and unique recovery

For a positive profile the following are equivalent: weak Hall, a routing, a dual certificate whose
residual is a contraction, and optimality of `u vᵀ` among all completions. The completion is unique
exactly when, in addition, the observed cells connect all rows and columns. The competitor may
differ from `u vᵀ` in every unobserved cell at once, with no restriction on its rank.
-/

namespace HallGrassmannian

section
variable {k m n : Nat}

/-- Entrywise square. -/
def sqv (u : Vec n) : Vec n := fun i => u i * u i

theorem massOn_sqv (u : Vec n) (S : Sel n) : massOn (sqv u) S = nsq (res S u) :=
  fsum_congr fun i => by simp only [res_apply, sqv]; split <;> grind

/-- `X` agrees with `u vᵀ` on every observed cell. -/
def Agrees (Ω : Mask m n) (u : Vec m) (v : Vec n) (X : Mat m n) : Prop :=
  ∀ i j, Ω i j = true → X i j = u i * v j

/-! ### From a routing to a contraction -/

/-- The certificate of a routing: `Y i j = Z i j / (u i * v j)`. -/
def routeCert (u : Vec m) (v : Vec n) (Z : Mat m n) : Mat m n := fun i j => Z i j / (u i * v j)

theorem routeCert_isCert {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z : Mat m n}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hZ : Routing Ω (sqv u) (sqv v) Z) :
    IsCert Ω u v (routeCert u v Z) := by
  refine ⟨fun i j h => by simp only [routeCert, hZ.supp i j h]; grind, funext fun i => ?_,
    funext fun j => ?_⟩
  · have h1 := hu i
    have e : mv (routeCert u v Z) v i = ∑ j, Z i j * (u i)⁻¹ := fsum_congr fun j => by
      have := hv j; simp only [routeCert]; grind
    rw [e, sum_mul_right, hZ.row, sqv]; grind
  · have h1 := hv j
    have e : mv (tr (routeCert u v Z)) u j = ∑ i, Z i j * (v j)⁻¹ := fsum_congr fun i => by
      have := hu i; simp only [routeCert, tr]; grind
    rw [e, sum_mul_right, hZ.col, sqv]; grind

/-- The loss of length under the certificate of a routing, as a sum of squares. -/
theorem routeCert_loss {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z : Mat m n}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hZ : Routing Ω (sqv u) (sqv v) Z) (h : Vec n) :
    nsq h - nsq (mv (routeCert u v Z) h) =
      ∑ i, ∑ j, Z i j * ((h j / v j - mv (routeCert u v Z) h i / u i) *
        (h j / v j - mv (routeCert u v Z) h i / u i)) := by
  generalize hw : mv (routeCert u v Z) h = w
  have e1 : ∀ i, ∑ j, Z i j * (h j / v j) = u i * w i := fun i => by
    rw [← hw, mv_apply, dot, ← sum_mul_left]
    exact fsum_congr fun j => by have := hu i; have := hv j; simp only [routeCert]; grind
  have e2 : ∑ i, ∑ j, Z i j * ((h j / v j) * (h j / v j)) = nsq h := by
    rw [sum_comm]
    refine fsum_congr fun j => ?_
    rw [sum_mul_right, hZ.col, sqv]; have := hv j; grind
  have e3 : ∀ i, ∑ j, Z i j * ((h j / v j - w i / u i) * (h j / v j - w i / u i)) =
      ∑ j, Z i j * ((h j / v j) * (h j / v j)) - w i * w i := fun i => by
    have e4 : ∑ j, Z i j * ((h j / v j - w i / u i) * (h j / v j - w i / u i)) =
        ∑ j, (Z i j * ((h j / v j) * (h j / v j)) - (Z i j * (h j / v j) * (2 * (w i / u i)) -
          Z i j * ((w i / u i) * (w i / u i)))) := fsum_congr fun j => by grind
    rw [e4, sum_sub, sum_sub, sum_mul_right, sum_mul_right, e1, hZ.row, sqv]
    have := hu i; grind
  rw [fsum_congr e3, sum_sub, e2]; rfl

theorem routeCert_bound {Ω : Mask m n} {u : Vec m} {v : Vec n} {Z : Mat m n}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hZ : Routing Ω (sqv u) (sqv v) Z) :
    BoundSq (routeCert u v Z) 1 := by
  refine ⟨by decide, fun h => ?_⟩
  have h1 := routeCert_loss hu hv hZ h
  have h2 : 0 ≤ ∑ i, ∑ j, Z i j * ((h j / v j - mv (routeCert u v Z) h i / u i) *
      (h j / v j - mv (routeCert u v Z) h i / u i)) :=
    fsum_nonneg fun i => fsum_nonneg fun j => Rat.mul_nonneg (hZ.nonneg i j) (sq_nonneg' _)
  grind

/-- The part of `h` orthogonal to `v`. -/
def perp (v : Vec n) (N : Rat) (h : Vec n) : Vec n := h - (N⁻¹ * dot v h) * v

theorem nsq_perp {v : Vec n} {N : Rat} (hN : 0 < N) (hv : nsq v = N) (h : Vec n) :
    nsq (perp v N h) = nsq h - dot v h * dot v h / N := by
  rw [perp, nsq_sub, nsq_smul, dot_smul_right, hv, dot_comm h v]; grind

theorem dot_perp {v : Vec n} {N : Rat} (hN : 0 < N) (hv : nsq v = N) (h : Vec n) :
    dot v (perp v N h) = 0 := by
  rw [perp, dot_sub_right, dot_smul_right]; change _ - _ * nsq v = 0; rw [hv]; grind

/-- The residual acts as the certificate on the part orthogonal to `v`. -/
theorem resid_mv_perp {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} {Y : Mat m n}
    (hY : IsCert Ω u v Y) (h : Vec n) : mv (resid u v N Y) h = mv Y (perp v N h) := by
  rw [resid_mv, perp, mv_sub, mv_smul, hY.row]

theorem sq_div_nonneg {a N : Rat} (hN : 0 < N) : 0 ≤ a * a / N :=
  div_nonneg' (sq_nonneg' a) (Rat.le_of_lt hN)

/-- A bound for the residual only has to be checked orthogonally to `v`. -/
theorem resid_bound_of_perp {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N)
    (hv : nsq v = N) {Y : Mat m n} (hY : IsCert Ω u v Y) {s : Rat} (hs : 0 ≤ s)
    (h : ∀ x, dot v x = 0 → nsq (mv Y x) ≤ s * nsq x) : BoundSq (resid u v N Y) s :=
  ⟨hs, fun x => by
    rw [resid_mv_perp hY]
    have h1 := h _ (dot_perp hN hv x)
    rw [nsq_perp hN hv] at h1
    have := Rat.mul_nonneg hs (sq_div_nonneg (a := dot v x) hN); grind⟩

theorem resid_bound {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N)
    (hv : nsq v = N) {Y : Mat m n} (hY : IsCert Ω u v Y) {s : Rat} (h : BoundSq Y s) :
    BoundSq (resid u v N Y) s := resid_bound_of_perp hN hv hY h.1 fun x _ => h.2 x

/-- Residual norm at most one is the same as `Y` being a contraction. -/
theorem cert_bound_iff {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N)
    (hu : nsq u = N) (hv : nsq v = N) {Y : Mat m n} (hY : IsCert Ω u v Y) :
    BoundSq (resid u v N Y) 1 ↔ BoundSq Y 1 := by
  refine ⟨fun h => ⟨by decide, fun x => ?_⟩, resid_bound hN hv hY⟩
  have e : mv Y x = mv (resid u v N Y) x + (N⁻¹ * dot v x) * u := by
    rw [resid_mv]; funext i; simp only [sub_apply, add_apply]; grind
  have e2 : dot (mv (resid u v N Y) x) u = 0 := by
    rw [resid_mv_perp hY, dot_comm, adjoint, hY.col, dot_perp hN hv]
  have h1 := h.2 (perp v N x)
  have e3 : mv (resid u v N Y) (perp v N x) = mv (resid u v N Y) x := by
    rw [resid_mv, dot_perp hN hv, resid_mv_perp hY]; funext i; simp only [sub_apply, smul_apply]
    grind
  rw [e3, nsq_perp hN hv] at h1
  have hne : N ≠ 0 := Rat.ne_of_gt hN
  have e4 : N⁻¹ * dot v x * (N⁻¹ * dot v x) * N = dot v x * dot v x / N := by grind
  rw [e, nsq_add, nsq_smul, dot_smul_right, e2, hu, e4]; grind

/-- A certificate with contractive residual makes `u vᵀ` optimal among all completions. -/
theorem cert_optimal {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hN : 0 < N)
    (hu : nsq u = N) (hv : nsq v = N) {Y : Mat m n} (hY : IsCert Ω u v Y)
    (hW : BoundSq (resid u v N Y) 1) {X : Mat m n} (hX : Agrees Ω u v X) : ¬ NucLt X N := by
  have h1 := (cert_bound_iff hN hu hv hY).1 hW
  refine not_nucLt_of_nucLe_dual h1 ?_
  have e : ip Y X = ip Y (outer u v) := fsum_congr fun i => fsum_congr fun j => by
    by_cases h : Ω i j = true
    · rw [hX i j h, outer]
    · rw [hY.supp i j (by simpa using h)]; grind
  rw [e, ip_outer, hY.row]; change N ≤ nsq u; rw [hu]; exact Rat.le_refl

/-- The target attains the value `N`. -/
theorem target_nucLe {u : Vec m} {v : Vec n} {N : Rat} (hu : nsq u = N) (hv : nsq v = N) :
    NucLe (outer u v) N :=
  nucLe_of_factor (colMat u) (colMat v) (mm_colMat u v) (by
    simp only [fsq, ip_colMat]; change nsq u + nsq v ≤ _; rw [hu, hv]; grind)

theorem profile_totals {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N) :
    ∑ i, sqv u i = ∑ j, sqv v j := hp.lenu.trans hp.lenv.symm

theorem weakHall_of_not_descent {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat}
    (hp : Profile u v N) (h : ∀ X, Agrees Ω u v X → ¬ NucLt X N) :
    WeakHall Ω (sqv u) (sqv v) := by
  intro S
  apply Classical.byContradiction
  intro hn
  rw [massOn_sqv, massOn_sqv, nsq_res_share hp.posN, nsq_res_share hp.posN] at hn
  have hab : share N v (nbhd Ω S) < share N u S := by
    apply Classical.byContradiction
    intro h'
    have := Rat.mul_nonneg (Rat.le_of_lt hp.posN) (b := share N v (nbhd Ω S) - share N u S)
      (by grind)
    grind
  obtain ⟨τ, -, h2⟩ := primal_descent hp.posN hp.lenu hp.lenv S hab
  exact h _ (fun i j hij => stepMat_observed u v S _ i j hij) h2

/-- **Hall, routing, certificate and optimality are the same condition.** -/
theorem hall_operator_equivalence {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat}
    (hp : Profile u v N) :
    (WeakHall Ω (sqv u) (sqv v) ↔ ∃ Z, Routing Ω (sqv u) (sqv v) Z) ∧
    (WeakHall Ω (sqv u) (sqv v) ↔ ∃ Y, IsCert Ω u v Y ∧ BoundSq (resid u v N Y) 1) ∧
    (WeakHall Ω (sqv u) (sqv v) ↔ ∀ X, Agrees Ω u v X → ¬ NucLt X N) := by
  have h1 : WeakHall Ω (sqv u) (sqv v) ↔ ∃ Z, Routing Ω (sqv u) (sqv v) Z :=
    weakHall_iff_routing (fun i => sq_nonneg' _) (fun j => sq_nonneg' _) (profile_totals hp)
  have h2 : (∃ Z, Routing Ω (sqv u) (sqv v) Z) →
      ∃ Y, IsCert Ω u v Y ∧ BoundSq (resid u v N Y) 1 := fun ⟨Z, hZ⟩ =>
    ⟨_, routeCert_isCert hp.posu hp.posv hZ, resid_bound hp.posN hp.lenv
      (routeCert_isCert hp.posu hp.posv hZ) (routeCert_bound hp.posu hp.posv hZ)⟩
  have h3 : (∃ Y, IsCert Ω u v Y ∧ BoundSq (resid u v N Y) 1) →
      ∀ X, Agrees Ω u v X → ¬ NucLt X N := fun ⟨Y, hY, hW⟩ X hX =>
    cert_optimal hp.posN hp.lenu hp.lenv hY hW hX
  have h4 := weakHall_of_not_descent (Ω := Ω) hp
  exact ⟨h1, ⟨fun h => h2 (h1.1 h), fun h => h4 (h3 h)⟩, ⟨fun h => h3 (h2 (h1.1 h)), h4⟩⟩

/-! ### Every completion, every factorization -/

/-- Rows and columns as one vertex set, with the scaled factor rows as points. -/
def point (u : Vec m) (v : Vec n) (L : Mat m k) (R : Mat n k) : Fin m ⊕ Fin n → Vec k
  | .inl i => (u i)⁻¹ * L i
  | .inr j => (v j)⁻¹ * R j

/-- **Exact excess formula.** For every factorization `L Rᵀ` of every completion, twice the excess
cost is the routing average of the squared distances between scaled factor rows. -/
theorem excess_formula {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N)
    {Z : Mat m n} (hZ : Routing Ω (sqv u) (sqv v) Z) (L : Mat m k) (R : Mat n k)
    (hX : Agrees Ω u v (mm L (tr R))) :
    ∑ i, ∑ j, Z i j * nsq (point u v L R (.inl i) - point u v L R (.inr j)) =
      fsq L + fsq R - 2 * N := by
  have e1 : ∑ i, ∑ j, Z i j * nsq ((u i)⁻¹ * L i) = fsq L := fsum_congr fun i => by
    rw [sum_mul_right, hZ.row, sqv, nsq_smul]
    have := hp.posu i
    change _ = nsq (L i); grind
  have e2 : ∑ i, ∑ j, Z i j * nsq ((v j)⁻¹ * R j) = fsq R := by
    rw [sum_comm]
    refine fsum_congr fun j => ?_
    rw [sum_mul_right, hZ.col, sqv, nsq_smul]
    have := hp.posv j
    change _ = nsq (R j); grind
  have e3 : ∑ i, ∑ j, Z i j = N := (fsum_congr hZ.row).trans hp.lenu
  have e4 : ∀ i j, Z i j * nsq (point u v L R (.inl i) - point u v L R (.inr j)) =
      Z i j * nsq ((u i)⁻¹ * L i) + Z i j * nsq ((v j)⁻¹ * R j) - 2 * Z i j := fun i j => by
    simp only [point, nsq_sub]
    by_cases ho : Ω i j = true
    · have h1 := hX i j ho
      have h2 : dot (L i) (R j) = u i * v j := h1
      rw [dot_smul_left, dot_smul_right, h2]
      have := hp.posu i; have := hp.posv j; grind
    · rw [hZ.supp i j (by simpa using ho)]; grind
  rw [fsum_congr fun i => fsum_congr (e4 i)]
  simp only [sum_add, sum_sub, sum_mul_left]
  rw [e1, e2, e3]

/-- Two vertices joined by a path of observed cells. -/
inductive Linked (Ω : Mask m n) : Fin m ⊕ Fin n → Fin m ⊕ Fin n → Prop
  | refl (p) : Linked Ω p p
  | edge {i j} : Ω i j = true → Linked Ω (.inl i) (.inr j)
  | symm {p q} : Linked Ω p q → Linked Ω q p
  | trans {p q r} : Linked Ω p q → Linked Ω q r → Linked Ω p r

/-- The observed cells connect all rows and columns. -/
def Connected (Ω : Mask m n) : Prop := ∀ p q, Linked Ω p q

/-- `f` becomes arbitrarily small along factorizations of `X` whose cost approaches `N`. -/
def Small (X : Mat m n) (N : Rat) (f : (k : Nat) → Mat m k → Mat n k → Rat) : Prop :=
  ∀ η, 0 < η → ∃ ε, 0 < ε ∧ ∀ k (L : Mat m k) (R : Mat n k), mm L (tr R) = X →
    fsq L + fsq R < 2 * (N + ε) → f k L R ≤ η

theorem Small.add {X : Mat m n} {N : Rat} {f g : (k : Nat) → Mat m k → Mat n k → Rat}
    (hf : Small X N f) (hg : Small X N g) : Small X N fun k L R => f k L R + g k L R := by
  intro η hη
  obtain ⟨a, ha, h1⟩ := hf (η / 2) (div_pos' hη (by decide))
  obtain ⟨b, hb, h2⟩ := hg (η / 2) (div_pos' hη (by decide))
  by_cases hab : a ≤ b
  · exact ⟨a, ha, fun k L R h h' => by
      have := h1 k L R h h'; have := h2 k L R h (by grind); grind⟩
  · exact ⟨b, hb, fun k L R h h' => by
      have := h1 k L R h (by grind); have := h2 k L R h h'; grind⟩

theorem Small.mono {X : Mat m n} {N : Rat} {f g : (k : Nat) → Mat m k → Mat n k → Rat}
    (hf : Small X N f) (h : ∀ k (L : Mat m k) (R : Mat n k), mm L (tr R) = X → g k L R ≤ f k L R) :
    Small X N g := fun η hη => by
  obtain ⟨a, ha, h1⟩ := hf η hη
  exact ⟨a, ha, fun k L R h2 h3 => Rat.le_trans (h k L R h2) (h1 k L R h2 h3)⟩

theorem Small.scale {X : Mat m n} {N c : Rat} (hc : 0 < c)
    {f g : (k : Nat) → Mat m k → Mat n k → Rat} (hf : Small X N f)
    (h : ∀ k (L : Mat m k) (R : Mat n k), mm L (tr R) = X → c * g k L R ≤ f k L R) :
    Small X N g := fun η hη => by
  obtain ⟨a, ha, h1⟩ := hf (c * η) (Rat.mul_pos hc hη)
  exact ⟨a, ha, fun k L R h2 h3 =>
    Rat.le_of_mul_le_mul_left (Rat.le_trans (h k L R h2) (h1 k L R h2 h3)) hc⟩

/-- If `(p - 1)² ≤ 2 δ + δ²` with `δ ≥ 0` small, then `p` is close to one on both sides. -/
theorem Small.near_one {X : Mat m n} {N : Rat} {p δ : (k : Nat) → Mat m k → Mat n k → Rat}
    (hδ : Small X N δ) (h0 : ∀ k (L : Mat m k) (R : Mat n k), 0 ≤ δ k L R)
    (h : ∀ k (L : Mat m k) (R : Mat n k), mm L (tr R) = X →
      (p k L R - 1) * (p k L R - 1) ≤ 2 * δ k L R + δ k L R * δ k L R) :
    Small X N (fun k L R => p k L R - 1) ∧ Small X N fun k L R => 1 - p k L R := by
  have key : ∀ η : Rat, 0 < η → ∃ ε, 0 < ε ∧ ∀ k (L : Mat m k) (R : Mat n k), mm L (tr R) = X →
      fsq L + fsq R < 2 * (N + ε) → (p k L R - 1) * (p k L R - 1) ≤ η * η := by
    intro η hη
    have h3 : 0 < η * η / 3 := div_pos' (Rat.mul_pos hη hη) (by decide)
    obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : Rat, 0 < c ∧ c ≤ 1 ∧ c ≤ η * η / 3 := by
      by_cases hle : η * η / 3 ≤ 1
      · exact ⟨_, h3, hle, Rat.le_refl⟩
      · exact ⟨1, by decide, Rat.le_refl, by grind⟩
    obtain ⟨a, ha, h1⟩ := hδ c hc
    refine ⟨a, ha, fun k L R h2 h4 => ?_⟩
    have h5 := h1 k L R h2 h4
    have h6 := h k L R h2
    have h7 := h0 k L R
    have h8 := Rat.mul_nonneg h7 (b := 1 - δ k L R) (by grind)
    grind
  constructor <;> intro η hη <;> obtain ⟨a, ha, h1⟩ := key η hη <;>
    refine ⟨a, ha, fun k L R h2 h3 => abs_le_of_sq (Rat.le_of_lt hη) ?_⟩ <;>
    have := h1 k L R h2 h3 <;> grind

/-- **Unique recovery from a connected mask under weak Hall.** Every completion whose nuclear norm
is at most `N` equals `u vᵀ`. The competitor is arbitrary on all unobserved cells. -/
theorem connected_unique {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N)
    (hc : Connected Ω) {Z : Mat m n} (hZ : Routing Ω (sqv u) (sqv v) Z) {X : Mat m n}
    (hX : Agrees Ω u v X) (hle : NucLe X N) : X = outer u v := by
  let P := fun (q : Fin m ⊕ Fin n) (k : Nat) (L : Mat m k) (R : Mat n k) => point u v L R q
  have hsum : Small X N fun k L R =>
      ∑ i, ∑ j, Z i j * nsq (P (.inl i) k L R - P (.inr j) k L R) := fun η hη =>
    ⟨η / 2, div_pos' hη (by decide), fun k L R h1 h2 => by
      have := excess_formula hp hZ L R (by rw [h1]; exact hX)
      simp only [P]; rw [this]; grind⟩
  have hpos : ∀ i j, 0 < Z i j →
      Small X N fun k L R => nsq (P (.inl i) k L R - P (.inr j) k L R) := fun i j hij =>
    hsum.scale hij fun k L R _ => by
      have h1 := le_fsum (f := fun i => ∑ j, Z i j * nsq (P (.inl i) k L R - P (.inr j) k L R))
        (fun i => fsum_nonneg fun j => Rat.mul_nonneg (hZ.nonneg i j) (nsq_nonneg _)) i
      have h2 := le_fsum (f := fun j => Z i j * nsq (P (.inl i) k L R - P (.inr j) k L R))
        (fun j => Rat.mul_nonneg (hZ.nonneg i j) (nsq_nonneg _)) j
      exact Rat.le_trans h2 h1
  -- inner products of scaled factor rows on observed cells
  have hinner : ∀ i j, Ω i j = true → ∀ k (L : Mat m k) (R : Mat n k), mm L (tr R) = X →
      dot (P (.inl i) k L R) (P (.inr j) k L R) = 1 := fun i j ho k L R h => by
    have h1 : dot (L i) (R j) = u i * v j := by
      have := hX i j ho; rw [← h] at this; exact this
    simp only [P, point, dot_smul_left, dot_smul_right, h1]
    have := hp.posu i; have := hp.posv j; grind
  have hunit : ∀ q, Small X N (fun k L R => nsq (P q k L R) - 1) ∧
      Small X N fun k L R => 1 - nsq (P q k L R) := by
    have gen : ∀ i j, 0 < Z i j → ∀ k (L : Mat m k) (R : Mat n k), mm L (tr R) = X →
        ∀ q, q = .inl i ∨ q = .inr j → (nsq (P q k L R) - 1) * (nsq (P q k L R) - 1) ≤
          2 * nsq (P (.inl i) k L R - P (.inr j) k L R) +
            nsq (P (.inl i) k L R - P (.inr j) k L R) *
              nsq (P (.inl i) k L R - P (.inr j) k L R) := by
      intro i j hij k L R h q hq
      have ho : Ω i j = true := by
        apply Classical.byContradiction
        intro hn; have := hZ.supp i j (by simpa using hn); grind
      have h1 := hinner i j ho k L R h
      have h2 := cauchy (P (.inl i) k L R) (P (.inr j) k L R)
      have h3 := nsq_nonneg (P (.inl i) k L R)
      have h4 := nsq_nonneg (P (.inr j) k L R)
      rw [nsq_sub, h1]
      rw [h1] at h2
      rcases hq with rfl | rfl <;>
      · generalize nsq (P (.inl i) k L R) = a at *
        generalize nsq (P (.inr j) k L R) = b at *
        have h5 := four_mul_le a b
        have h6 : 2 ≤ a + b := abs_le_of_sq (by grind) (by grind)
        have h7 := Rat.mul_nonneg h4 (b := a + b - 2) (by grind)
        have h8 := Rat.mul_nonneg h3 (b := a + b - 2) (by grind)
        grind
    intro q
    match q with
    | .inl i =>
      have h1 : 0 < ∑ j, Z i j := by rw [hZ.row]; exact sq_pos (Rat.ne_of_gt (hp.posu i))
      obtain ⟨j, hj⟩ := exists_ne_of_fsum_pos h1
      exact (hpos i j hj).near_one (fun _ _ _ => nsq_nonneg _) fun k L R h =>
        gen i j hj k L R h _ (.inl rfl)
    | .inr j =>
      have h1 : 0 < ∑ i, Z i j := by rw [hZ.col]; exact sq_pos (Rat.ne_of_gt (hp.posv j))
      obtain ⟨i, hi⟩ := exists_ne_of_fsum_pos h1
      exact (hpos i j hi).near_one (fun _ _ _ => nsq_nonneg _) fun k L R h =>
        gen i j hi k L R h _ (.inr rfl)
  -- distances vanish along observed cells, including cells that carry no flow
  have hdist : ∀ {p q}, Linked Ω p q → Small X N fun k L R => nsq (P p k L R - P q k L R) := by
    intro p q h
    induction h with
    | refl p =>
      exact fun η hη => ⟨1, by decide, fun k L R _ _ => by
        have : nsq (P p k L R - P p k L R) = 0 := by rw [nsq_sub]; simp only [nsq]; grind
        change nsq (P p k L R - P p k L R) ≤ η
        rw [this]; exact Rat.le_of_lt hη⟩
    | @edge i j ho =>
      refine ((hunit (.inl i)).1.add (hunit (.inr j)).1).mono fun k L R h => ?_
      rw [nsq_sub, hinner i j ho k L R h]; grind
    | symm _ ih =>
      refine ih.mono fun k L R _ => ?_
      rw [nsq_sub, nsq_sub, dot_comm]; grind
    | @trans p q r _ _ ih1 ih2 =>
      refine ((ih1.add ih1).add (ih2.add ih2)).mono fun k L R _ => ?_
      have h1 := nsq_nonneg (P p k L R - P q k L R - (P q k L R - P r k L R))
      have h2 : P p k L R - P r k L R = P p k L R - P q k L R + (P q k L R - P r k L R) := by
        funext i; simp only [sub_apply, add_apply]; grind
      rw [nsq_sub] at h1
      rw [h2, nsq_add]; grind
  funext i j
  have huv := Rat.mul_pos (hp.posu i) (hp.posv j)
  have hval : ∀ k (L : Mat m k) (R : Mat n k), mm L (tr R) = X →
      X i j / (u i * v j) = dot (P (.inl i) k L R) (P (.inr j) k L R) := fun k L R h => by
    have h1 : dot (L i) (R j) = X i j := by rw [← h]; rfl
    simp only [P, point, dot_smul_left, dot_smul_right, h1]
    have := hp.posu i; have := hp.posv j; grind
  have h1 : Small X N fun _ _ _ => X i j / (u i * v j) - 1 := by
    refine ((hunit (.inl i)).1.add (hunit (.inr j)).1).scale (c := 2) (by decide) fun k L R h => ?_
    rw [hval k L R h]
    have := nsq_nonneg (P (.inl i) k L R - P (.inr j) k L R)
    rw [nsq_sub] at this; grind
  have h2 : Small X N fun _ _ _ => 1 - X i j / (u i * v j) := by
    refine (((hunit (.inl i)).2.add (hunit (.inr j)).2).add
      (hdist (hc (.inl i) (.inr j)))).scale (c := 2) (by decide) fun k L R h => ?_
    rw [hval k L R h, nsq_sub]; grind
  have fin : ∀ c : Rat, Small X N (fun _ _ _ => c) → c ≤ 0 := fun c hs => by
    apply Classical.byContradiction
    intro hn
    obtain ⟨ε, he, h3⟩ := hs (c / 2) (div_pos' (by grind) (by decide))
    obtain ⟨k, L, R, h4, h5⟩ := hle (N + ε) (by grind)
    have := h3 k L R h4 h5; grind
  have h3 := fin _ h1
  have h4 := fin _ h2
  have h5 : X i j / (u i * v j) = 1 := by grind
  simp only [outer]; grind

/-- The same statement for a perturbation `H` that vanishes on the observed cells. -/
theorem connected_no_perturbation {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat}
    (hp : Profile u v N) (hc : Connected Ω) (hH : WeakHall Ω (sqv u) (sqv v)) {H : Mat m n}
    (h0 : ∀ i j, Ω i j = true → H i j = 0) (hle : NucLe (outer u v + H) N) :
    ∀ i j, H i j = 0 := by
  obtain ⟨Z, hZ⟩ := (hall_operator_equivalence hp).1.1 hH
  have h1 := connected_unique hp hc hZ (X := outer u v + H) (fun i j h => by
    simp only [madd_apply, add_apply, outer, h0 i j h]; grind) hle
  intro i j
  have := congrFun (congrFun h1 i) j
  simp only [madd_apply, add_apply] at this; grind

/-! ### A disconnected mask always has a second minimizer -/

open Classical in
/-- Sign `-1` on the vertices linked to `p`, sign `1` elsewhere. -/
noncomputable def side (Ω : Mask m n) (p q : Fin m ⊕ Fin n) : Rat := if Linked Ω p q then -1 else 1

theorem side_sq (Ω : Mask m n) (p q : Fin m ⊕ Fin n) : side Ω p q * side Ω p q = 1 := by
  unfold side; split <;> grind

theorem side_edge {Ω : Mask m n} (p : Fin m ⊕ Fin n) {i : Fin m} {j : Fin n} (h : Ω i j = true) :
    side Ω p (.inl i) = side Ω p (.inr j) := by
  unfold side
  have : Linked Ω p (.inl i) ↔ Linked Ω p (.inr j) :=
    ⟨fun h1 => h1.trans (.edge h), fun h1 => h1.trans (.symm (.edge h))⟩
  by_cases h1 : Linked Ω p (.inl i)
  · simp only [h1, this.1 h1, ite_true]
  · have h3 : ¬ Linked Ω p (.inr j) := fun h2 => h1 (this.2 h2)
    simp only [h1, h3, ite_false]

theorem routing_covers {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N)
    {Z : Mat m n} (hZ : Routing Ω (sqv u) (sqv v) Z) :
    (∀ i, ∃ j, Ω i j = true ∧ 0 < Z i j) ∧ ∀ j, ∃ i, Ω i j = true ∧ 0 < Z i j := by
  have ho : ∀ i j, 0 < Z i j → Ω i j = true := fun i j h => by
    apply Classical.byContradiction
    intro hn; have := hZ.supp i j (by simpa using hn); grind
  constructor
  · intro i
    have h1 : 0 < ∑ j, Z i j := by rw [hZ.row]; exact sq_pos (Rat.ne_of_gt (hp.posu i))
    obtain ⟨j, hj⟩ := exists_ne_of_fsum_pos h1
    exact ⟨j, ho i j hj, hj⟩
  · intro j
    have h1 : 0 < ∑ i, Z i j := by rw [hZ.col]; exact sq_pos (Rat.ne_of_gt (hp.posv j))
    obtain ⟨i, hi⟩ := exists_ne_of_fsum_pos h1
    exact ⟨i, ho i j hi, hi⟩

theorem disconnected_second {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat} (hp : Profile u v N)
    {Z : Mat m n} (hZ : Routing Ω (sqv u) (sqv v) Z) (hc : ¬ Connected Ω) :
    ∃ X, Agrees Ω u v X ∧ NucLe X N ∧ X ≠ outer u v := by
  obtain ⟨p, hp'⟩ := Classical.not_forall.1 hc
  obtain ⟨q, hq⟩ := Classical.not_forall.1 hp'
  let x : Vec m := fun i => side Ω p (.inl i) * u i
  let y : Vec n := fun j => side Ω p (.inr j) * v j
  have ex : nsq x = N := by
    rw [← hp.lenu]; exact fsum_congr fun i => by
      have := side_sq Ω p (.inl i); simp only [x]; grind
  have ey : nsq y = N := by
    rw [← hp.lenv]; exact fsum_congr fun j => by
      have := side_sq Ω p (.inr j); simp only [y]; grind
  refine ⟨outer x y, fun i j h => ?_, target_nucLe ex ey, fun he => ?_⟩
  · have h1 := side_edge p h; have h2 := side_sq Ω p (.inr j)
    simp only [outer, x, y]; grind
  · obtain ⟨cr, cc⟩ := routing_covers hp hZ
    have rowin : ∃ i, Linked Ω p (.inl i) := by
      match p with
      | .inl i => exact ⟨i, .refl _⟩
      | .inr j => obtain ⟨i, hi, _⟩ := cc j; exact ⟨i, .symm (.edge hi)⟩
    have colout : ∃ j, ¬ Linked Ω p (.inr j) := by
      match q with
      | .inr j => exact ⟨j, hq⟩
      | .inl i => obtain ⟨j, hj, _⟩ := cr i; exact ⟨j, fun h => hq (h.trans (.symm (.edge hj)))⟩
    obtain ⟨i, hi⟩ := rowin
    obtain ⟨j, hj⟩ := colout
    have h1 := congrFun (congrFun he i) j
    simp only [outer, x, y, side, hi, hj, ite_true, ite_false] at h1
    have := Rat.mul_pos (hp.posu i) (hp.posv j); grind

/-- **Unique recovery is exactly weak Hall together with connectivity.** -/
theorem unique_iff_connected_hall {Ω : Mask m n} {u : Vec m} {v : Vec n} {N : Rat}
    (hp : Profile u v N) :
    (∀ X, Agrees Ω u v X → NucLe X N → X = outer u v) ↔
      Connected Ω ∧ WeakHall Ω (sqv u) (sqv v) := by
  constructor
  · intro h
    have hH : WeakHall Ω (sqv u) (sqv v) := weakHall_of_not_descent hp fun X hX hn => by
      have h1 := h X hX hn.le
      subst h1
      have hW : BoundSq (N⁻¹ * outer u v) 1 := ⟨by decide, fun x => by
        rw [smul_mv, outer_mv, nsq_smul, nsq_smul, hp.lenu]
        have h2 := cauchy v x
        rw [hp.lenv] at h2
        have h3 := Rat.inv_pos.2 hp.posN
        have h4 := Rat.mul_nonneg (Rat.le_of_lt h3) (b := N * nsq x - dot v x * dot v x) (by grind)
        have hN := Rat.ne_of_gt hp.posN
        have e : N⁻¹ * N⁻¹ * (dot v x * dot v x * N) =
          nsq x - N⁻¹ * (N * nsq x - dot v x * dot v x) := by grind
        rw [e]; grind⟩
      refine not_nucLt_of_nucLe_dual hW ?_ hn
      rw [ip_smul_left, ip_outer_outer]
      have h1 := hp.lenu; have h2 := hp.lenv; have hN := Rat.ne_of_gt hp.posN
      simp only [nsq] at h1 h2; rw [h1, h2]
      have e : N⁻¹ * (N * N) = N := by grind
      rw [e]; exact Rat.le_refl
    refine ⟨Classical.byContradiction fun hc => ?_, hH⟩
    obtain ⟨Z, hZ⟩ := (hall_operator_equivalence hp).1.1 hH
    obtain ⟨X, h1, h2, h3⟩ := disconnected_second hp hZ hc
    exact h3 (h X h1 h2)
  · rintro ⟨hc, hH⟩ X hX hle
    obtain ⟨Z, hZ⟩ := (hall_operator_equivalence hp).1.1 hH
    exact connected_unique hp hc hZ hX hle

end

end HallGrassmannian
