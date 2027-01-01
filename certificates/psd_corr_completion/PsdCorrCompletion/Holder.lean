import PsdCorrCompletion.Core
import PsdCorrCompletion.CycleElliptope

namespace PsdCorrCompletion.Holder

abbrev Table := Mat
def total {n : Nat} (A : Table n) := fsum fun i => fsum (A i)

theorem mono {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) : fsum f ≤ fsum g := by
  have t := fsum_nonneg (f := fun i => g i + (-1) * f i) fun i => by have := h i; grind
  rw [fsum_add, fsum_mul_left] at t
  grind

theorem total_le {n : Nat} {A B : Table n} (h : ∀ i j, A i j ≤ B i j) : total A ≤ total B :=
  mono fun i => mono (h i)

theorem total_scale {n : Nat} (c : Rat) (A : Table n) :
    total (fun i j => c * A i j) = c * total A := dsum_mul_left c A

theorem cs {n : Nat} (A B : Table n) : frobInner A B * frobInner A B ≤
    frobNormSq A * frobNormSq B := frob_cauchy_schwarz A B

variable {n k : Nat}

def l1 (A : Table n) := total fun i j => (A i j).abs
def dot (A B : Table n) := total fun i j => A i j * B i j
def bounded (A : Table n) (r : Rat) := ∀ i j, -r ≤ A i j ∧ A i j ≤ r

theorem entry_bound {x b : Rat} (h : -b ≤ x ∧ x ≤ b) (y : Rat) : x * y ≤ b * y.abs := by
  by_cases hy : 0 ≤ y
  · rw [Rat.abs_of_nonneg hy]
    have := Rat.mul_nonneg (show 0 ≤ b - x by grind) hy
    grind
  · rw [Rat.abs_of_nonpos (by grind)]
    have := Rat.mul_nonneg (show 0 ≤ b + x by grind) (show 0 ≤ -y by grind)
    grind

theorem holder_one {A : Table n} {b : Rat} (hb : bounded A b) (D : Table n) :
    dot A D ≤ b * l1 D := by
  unfold dot l1
  rw [← total_scale]
  exact total_le fun i j => entry_bound (hb i j) _

/-- Any separating functional works. The defect is measured before the repair D. -/
theorem repair {A D : Table n} {gap b r : Rat} (hg : 0 ≤ gap) (h : gap ≤ dot A D)
    (hb : bounded A b) (hr : bounded D r) :
    gap ≤ b * l1 D ∧ gap ≤ r * l1 A ∧ gap * gap ≤ dot A A * dot D D := by
  have he : dot A D = dot D A := by unfold dot; congr 1; funext i j; grind
  have hc : dot A D * dot A D ≤ dot A A * dot D D := cs A D
  have hs := Rat.mul_nonneg (show 0 ≤ dot A D - gap by grind) (show 0 ≤ dot A D + gap by grind)
  have := holder_one hb D
  have := holder_one hr A
  grind

/-- Uniform weights give the Reynolds average of a finite orbit. -/
def average (w : Fin k → Rat) (A : Fin k → Table n) : Table n :=
  fun i j => fsum fun g => w g * A g i j

theorem mean_le {w f : Fin k → Rat} {b : Rat} (hw : ∀ g, 0 ≤ w g) (hu : fsum w = 1)
    (h : ∀ g, f g ≤ b) : (fsum fun g => w g * f g) ≤ b := by
  have h1 := mono (f := fun g => w g * f g) (g := fun g => w g * b) fun g => by
    have := Rat.mul_nonneg (hw g) (show 0 ≤ b - f g by have := h g; grind)
    grind
  rw [fsum_mul_right, hu] at h1
  grind

theorem exchange (w : Fin k → Rat) (A : Fin k → Table n) :
    total (average w A) = fsum fun g => w g * total (A g) := by
  unfold total average
  simp only [← fsum_mul_left]
  rw [fsum_comm (fun g i => fsum fun j => w g * A g i j)]
  exact fsum_congr fun i => fsum_comm _

/-- A common separation bound survives averaging, including equality by applying
the same result to the negative direction. -/
theorem average_pairing {w : Fin k → Rat} (hw : ∀ g, 0 ≤ w g) (hu : fsum w = 1)
    {A : Fin k → Table n} {D : Table n} {gap : Rat} (h : ∀ g, gap ≤ dot (A g) D) :
    gap ≤ dot (average w A) D := by
  have e : dot (average w A) D = fsum fun g => w g * dot (A g) D := by
    unfold dot
    rw [← exchange w (fun g i j => A g i j * D i j)]
    congr 1
    funext i j
    unfold average
    rw [← fsum_mul_right]
    exact fsum_congr fun g => by grind
  rw [e]
  have h1 := mono (f := fun g => w g * gap) (g := fun g => w g * dot (A g) D) fun g => by
    have := Rat.mul_nonneg (hw g) (show 0 ≤ dot (A g) D - gap by have := h g; grind)
    grind
  rw [fsum_mul_right, hu] at h1
  grind

/-- Jensen's inequality for the three denominators. Signed permutations of one
table have common bounds b, s and q. -/
theorem reynolds {w : Fin k → Rat} (hw : ∀ g, 0 ≤ w g) (hu : fsum w = 1)
    {A : Fin k → Table n} {b s q : Rat} (hb : ∀ g, bounded (A g) b)
    (hs : ∀ g, l1 (A g) ≤ s) (hq : ∀ g, dot (A g) (A g) ≤ q) :
    bounded (average w A) b ∧ l1 (average w A) ≤ s ∧
      dot (average w A) (average w A) ≤ q := by
  refine ⟨fun i j => ⟨?_, mean_le hw hu fun g => (hb g i j).2⟩, ?_, ?_⟩
  · have h := mean_le (f := fun g => (-1) * A g i j) (b := b) hw hu fun g => by
      have := hb g i j; grind
    have e : (fsum fun g => w g * (-1 * A g i j)) = -1 * average w A i j := by
      unfold average; rw [← fsum_mul_left]; exact fsum_congr fun g => by grind
    grind
  · have h := mean_le hw hu hs
    unfold l1 at *
    rw [← exchange w (fun g i j => (A g i j).abs)] at h
    refine Rat.le_trans (total_le fun i j => ?_) h
    by_cases hx : 0 ≤ average w A i j
    · rw [Rat.abs_of_nonneg hx]
      exact mono fun g => by
        have := Rat.mul_nonneg (hw g) (show 0 ≤ (A g i j).abs - A g i j by
          by_cases ha : 0 ≤ A g i j
          · rw [Rat.abs_of_nonneg ha]; grind
          · rw [Rat.abs_of_nonpos (by grind)]; grind)
        grind
    · rw [Rat.abs_of_nonpos (by grind), show -average w A i j = -1 * average w A i j by grind]
      unfold average
      rw [← fsum_mul_left]
      exact mono fun g => by
        have := Rat.mul_nonneg (hw g) (show 0 ≤ (A g i j).abs + A g i j by
          by_cases ha : 0 ≤ A g i j
          · rw [Rat.abs_of_nonneg ha]; grind
          · rw [Rat.abs_of_nonpos (by grind)]; grind)
        grind
  · have h := mean_le hw hu hq
    unfold dot at *
    rw [← exchange w (fun g i j => A g i j * A g i j)] at h
    refine Rat.le_trans (total_le fun i j => ?_) h
    let x := average w A i j
    have t := mono (f := fun g => (2 * x) * (w g * A g i j) + (-(x*x)) * w g)
        (g := fun g => w g * (A g i j * A g i j)) fun g => by
      have := Rat.mul_nonneg (hw g) (sq_nonneg (A g i j - x))
      grind
    rw [fsum_add, fsum_mul_left, fsum_mul_left, hu] at t
    change 2 * x * x + -(x*x) * 1 ≤ average w (fun g i j => A g i j * A g i j) i j at t
    grind

/-- Only observed off-diagonal entries can contribute. The sums here count both
orientations. For symmetric data, halve the L1 and squared L2 sums to count edges. -/
theorem elliptope {E : Mask n} {l : List (Rat × Vec n)} (hl : Weighted l)
    (hz : Supported E (sosMat l)) {M X : Mat n} (hm : IsUnitDiag M)
    (hx : IsUnitDiag X) (hp : IsPsd X) (hn : frobInner (sosMat l) M ≤ 0)
    {b r : Rat} (hb : bounded (offDiag (sosMat l)) b)
    (hr : bounded (onMask E (offDiag fun i j => X i j - M i j)) r) :
    let D := onMask E (offDiag fun i j => X i j - M i j)
    let A := offDiag (sosMat l)
    let gap := -frobInner (sosMat l) M
    gap ≤ b * l1 D ∧ gap ≤ r * l1 A ∧ gap * gap ≤ dot A A * dot D D := by
  refine repair (by grind) ?_ hb hr
  have ht := frobInner_sosMat_nonneg hl hp
  have h : frobInner (sosMat l) X = frobInner (sosMat l) M +
      dot (offDiag (sosMat l)) (onMask E (offDiag fun i j => X i j - M i j)) := by
    rw [frobInner_unitDiag hx, frobInner_unitDiag hm]
    change _ = _ + frobInner _ _
    rw [show ∀ a b c : Rat, a + b + c = a + (b + c) by intros; grind, ← frobInner_add_right]
    congr 1
    refine frobInner_congr fun i j => ?_
    by_cases h : i = j
    · simp [offDiag, h]
    · cases he : E i j with
      | true => simp [offDiag, onMask, h, he]; grind
      | false => simp [offDiag, h, hz i j he]
  grind

/-- Rotate each square through the negative edge. A fifth shift negates its
vector, so the outer product returns to its starting value. -/
def shift (v : Vec 5) : Vec 5 := vec [-v 4, v 0, v 1, v 2, v 3]

def fanAverage : List (Rat × Vec 5) :=
  (c5Terms (5/6)).flatMap fun (w, v) =>
    [v, shift v, shift (shift v), shift (shift (shift v)), shift (shift (shift (shift v)))]
      |>.map fun u => (w/5, u)

set_option maxHeartbeats 2000000 in
/-- A single certificate proves all three lower bounds for arbitrary repairs. -/
theorem c5_repair {X : Mat 5} (hp : IsPsd X) (hx : IsUnitDiag X) {r : Rat}
    (hr : bounded (onMask c5Mask (offDiag fun i j => X i j - c5Partial (5/6) i j)) r) :
    let D := onMask c5Mask (offDiag fun i j => X i j - c5Partial (5/6) i j)
    55/468 ≤ l1 D / 2 ∧ 605/219024 ≤ dot D D / 2 ∧ 11/468 ≤ r := by
  have hw : Weighted fanAverage := by
    simp [Weighted, fanAverage, c5Terms]; intros; grind
  have hz : Supported c5Mask (sosMat fanAverage) := by unfold Supported; decide +kernel
  have hm : IsUnitDiag (c5Partial (5/6)) := by unfold IsUnitDiag; decide +kernel
  have he : frobInner (sosMat fanAverage) (c5Partial (5/6)) = -55/81 := by decide +kernel
  let A := offDiag (sosMat fanAverage)
  have hb : bounded A (26/9) := by unfold bounded; decide +kernel
  have hs : l1 A = 260/9 := by decide +kernel
  have hq : dot A A = 6760/81 := by decide +kernel
  have h := elliptope hw hz hm hx hp (by rw [he]; decide +kernel) hb hr
  dsimp only at h ⊢
  rw [he, hs, hq] at h
  grind

end PsdCorrCompletion.Holder
