import LibPart

/-! ## Part 2. Quaternary Krawtchouk polynomials and exact Farkas certificates -/

def descFact (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n - k) * descFact n k

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fact k

/-- binomial coefficient `C(n,k) = n(n-1)...(n-k+1)/k!` (`0` if `k > n`). -/
def binom (n k : Nat) : Nat := if k ≤ n then descFact n k / fact k else 0

/-- textbook quaternary Krawtchouk polynomial
`K_j(x) = sum_{s=0}^{j} (-1)^s 3^(j-s) C(x,s) C(n-x,j-s)` (length `n`). -/
def kraw (n j x : Nat) : Int :=
  total (List.range (j+1)) (fun s => (-1 : Int)^s * (3 : Int)^(j-s) * (binom x s : Int) * (binom (n-x) (j-s) : Int))

/-- An LP instance: Delsarte system for a linear `[n, k]_4` code with `M = 4^k` words,
weights restricted to `xs`, MacWilliams rows `j` listed in `js` (with Farkas multiplier),
and the Hermitian-rank window `slo <= sum_{x even} A_x <= shi` (nonzero even words). -/
structure LP where
  n : Nat
  M : Int
  xs : List Nat
  slo : Int
  shi : Int
  js : List (Nat × Int)
  Y : Int
  P : Int
  Q : Int

def evenA (A : Nat → Int) (x : Nat) : Int := if x % 2 = 0 then A x else 0
def oddA (A : Nat → Int) (x : Nat) : Int := if x % 2 = 0 then 0 else A x

/-- the weight distribution `A` (nonzero words) satisfies the LP. -/
def Feasible (L : LP) (A : Nat → Int) : Prop :=
  (∀ x ∈ L.xs, 0 ≤ A x) ∧ total L.xs A = L.M - 1 ∧
  (∀ jz ∈ L.js, 0 ≤ kraw L.n jz.1 0 + total L.xs (fun x => A x * kraw L.n jz.1 x)) ∧
  total L.xs (evenA A) ≤ L.shi ∧ total L.xs (oddA A) ≤ L.M - 1 - L.slo

def coef (L : LP) (x : Nat) : Int :=
  L.Y - total L.js (fun jz => jz.2 * kraw L.n jz.1 x) + (if x % 2 = 0 then L.P else L.Q)

def objv (L : LP) : Int :=
  L.Y * (L.M - 1) + total L.js (fun jz => jz.2 * kraw L.n jz.1 0) + L.P * L.shi + L.Q * (L.M - 1 - L.slo)

/-- exact (integer) Farkas certificate check. -/
def certOK (L : LP) : Bool :=
  L.js.all (fun jz => decide (0 ≤ jz.2)) && decide (0 ≤ L.P) && decide (0 ≤ L.Q) &&
  L.xs.all (fun x => decide (0 ≤ coef L x)) && decide (objv L < 0)

/-- **Weak duality.** A valid certificate rules out every feasible weight distribution. -/
theorem certOK_sound (L : LP) (h : certOK L = true) (A : Nat → Int) : ¬ Feasible L A := by
  intro ⟨hA, hsum, hmw, hev, hod⟩
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hz, hP⟩, hQ⟩, hrow⟩, hobj⟩ := h
  -- T = sum_x A_x * coef_x >= 0
  have hT : 0 ≤ total L.xs (fun x => A x * coef L x) :=
    total_nonneg _ _ (fun x hx => Int.mul_nonneg (hA x hx) (hrow x hx))
  -- expand A_x * coef_x
  have hexp : ∀ x, A x * coef L x =
      L.Y * A x + (- total L.js (fun jz => jz.2 * (A x * kraw L.n jz.1 x)))
        + (L.P * evenA A x + L.Q * oddA A x) := by
    intro x
    have h1 : A x * total L.js (fun jz => jz.2 * kraw L.n jz.1 x) =
        total L.js (fun jz => jz.2 * (A x * kraw L.n jz.1 x)) := by
      rw [← total_mul_left]
      apply total_congr
      intro jz _
      rw [Int.mul_left_comm]
    have hc : coef L x = L.Y - total L.js (fun jz => jz.2 * kraw L.n jz.1 x)
        + (if x % 2 = 0 then L.P else L.Q) := rfl
    rw [hc, Int.mul_add, Int.mul_sub, h1, Int.mul_comm (A x) L.Y]
    unfold evenA oddA
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte, Int.mul_zero]; rw [Int.mul_comm (A x) L.P]; omega
    · simp only [hx, ↓reduceIte, Int.mul_zero]; rw [Int.mul_comm (A x) L.Q]; omega
  have hT2 : total L.xs (fun x => A x * coef L x) =
      L.Y * total L.xs A
      + (- total L.js (fun jz => jz.2 * total L.xs (fun x => A x * kraw L.n jz.1 x)))
      + (L.P * total L.xs (evenA A) + L.Q * total L.xs (oddA A)) := by
    rw [total_congr _ _ _ (fun x _ => hexp x), total_add, total_add, total_add,
      total_neg, total_mul_left, total_mul_left, total_mul_left, total_swap]
    congr 2
    congr 1
    apply total_congr
    intro jz _
    rw [total_mul_left]
  -- bound the MacWilliams part
  have hmw2 : - total L.js (fun jz => jz.2 * total L.xs (fun x => A x * kraw L.n jz.1 x))
      ≤ total L.js (fun jz => jz.2 * kraw L.n jz.1 0) := by
    have := total_le L.js (fun jz => jz.2 * (- kraw L.n jz.1 0))
      (fun jz => jz.2 * total L.xs (fun x => A x * kraw L.n jz.1 x))
      (fun jz hjz => Int.mul_le_mul_of_nonneg_left (by have := hmw jz hjz; omega) (hz jz hjz))
    have e : total L.js (fun jz => jz.2 * (- kraw L.n jz.1 0)) =
        - total L.js (fun jz => jz.2 * kraw L.n jz.1 0) := by
      rw [← total_neg]; apply total_congr; intro jz _; rw [Int.mul_neg]
    omega
  have hP2 : L.P * total L.xs (evenA A) ≤ L.P * L.shi := Int.mul_le_mul_of_nonneg_left hev hP
  have hQ2 : L.Q * total L.xs (oddA A) ≤ L.Q * (L.M - 1 - L.slo) := Int.mul_le_mul_of_nonneg_left hod hQ
  have hY : L.Y * total L.xs A = L.Y * (L.M - 1) := by rw [hsum]
  unfold objv at hobj
  omega

/-! ### Hermitian-rank parity counts -/

/-- number of even-weight words (incl. 0) of a linear code of size `M = 4^k` with
Hermitian rank `h`:  `E_h = M/2 + (-1)^h M/2^(h+1)`. -/
def Eh (h : Nat) (M : Int) : Int := M / 2 + (-1 : Int)^h * (M / (2 : Int)^(h+1))

/-- (zeros, ones) of the model form `sum_{i<h} N(x_i)` on `F_4^h`, `N(x) = x^3 = [x != 0]`. -/
def zc : Nat → Int × Int
  | 0 => (1, 0)
  | h+1 => ((zc h).1 + 3 * (zc h).2, (zc h).2 + 3 * (zc h).1)

/-- closed form: `2 z_h = 4^h + (-2)^h`. -/
theorem zc_closed (h : Nat) : 2 * (zc h).1 = (4 : Int)^h + (-2 : Int)^h ∧ (zc h).1 + (zc h).2 = (4 : Int)^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    simp only [zc]
    rw [Int.pow_succ, Int.pow_succ]
    obtain ⟨h1, h2⟩ := ih
    constructor <;> omega

/-- brute-force count over all vectors of `F_4^h` (entries `0..3`, `N(x) = [x != 0]`). -/
def vecs : Nat → List (List Nat)
  | 0 => [[]]
  | h+1 => (vecs h).flatMap (fun v => [0, 1, 2, 3].map (fun a => a :: v))

def evenNZ (v : List Nat) : Bool := (v.filter (· != 0)).length % 2 == 0

theorem zc_bruteforce : ∀ h ∈ [0, 1, 2, 3, 4],
    (((vecs h).filter evenNZ).length : Int) = (zc h).1 := by decide +kernel

/-- `E_h = |radical| * z_h` with `|radical| = 4^(k-h)`, for all `1 <= k <= 20`, `h <= k`. -/
theorem Eh_eq_radical_times_zeros : ∀ k ∈ List.range' 1 20, ∀ h ∈ List.range (k+1),
    Eh h ((4 : Int)^k) = (4 : Int)^(k-h) * (zc h).1 := by decide +kernel

/-! ### Case coverage of all Hermitian ranks -/

def fullXs (n d : Nat) : List Nat := List.range' d (n + 1 - d)
def evenXs (n d : Nat) : List Nat := (fullXs n d).filter (fun x => decide (x % 2 = 0))

/-- LP case `c` covers Hermitian rank `h` of an `[n,k,>=d]` code. -/
def coversH (n d : Nat) (M : Int) (h : Nat) (c : LP) : Bool :=
  decide (c.slo ≤ Eh h M - 1) && decide (Eh h M - 1 ≤ c.shi) &&
  (c.xs == fullXs n d || (decide (Eh h M = M) && c.xs == evenXs n d))

/-- all ranks `h` with `k - h <= n/2` (the radical is Hermitian self-orthogonal) are covered
by certified-infeasible cases. -/
def cellOK (n k d : Nat) (cases : List LP) : Bool :=
  let M : Int := (4 : Int)^k
  cases.all (fun c => certOK c && c.n == n && c.M == M && c.js.all (fun jz => decide (jz.1 ≤ n))) &&
  (List.range' (k - n / 2) (k + 1 - (k - n / 2))).all (fun h => cases.any (coversH n d M h))

/-- as `cellOK`, but ranks `h <= 1` (d odd) may instead be discharged by the extension
lemma, i.e. by a fully certified cell `[n+1, k, >= d+1]`. -/
def cellExtOK (n k d : Nat) (cases ext : List LP) : Bool :=
  let M : Int := (4 : Int)^k
  d % 2 == 1 && cellOK (n+1) k (d+1) ext &&
  cases.all (fun c => certOK c && c.n == n && c.M == M && c.js.all (fun jz => decide (jz.1 ≤ n))) &&
  (List.range' (k - n / 2) (k + 1 - (k - n / 2))).all
    (fun h => cases.any (coversH n d M h) || decide (h ≤ 1))

/-! ### Semantic layer: the Hermitian-rank-`h` Delsarte system -/

/-- The Delsarte system of a linear `[n, k, >= d]_4` code of Hermitian rank `h`:
`A x` (`d <= x <= n`) is the number of codewords of weight `x`; the `j`-th MacWilliams
transform is nonnegative; and exactly `E_h - 1` nonzero codewords have even weight. -/
def DelsarteH (n k d h : Nat) (A : Nat → Int) : Prop :=
  (∀ x ∈ fullXs n d, 0 ≤ A x) ∧
  total (fullXs n d) A = (4 : Int)^k - 1 ∧
  (∀ j, j ≤ n → 0 ≤ kraw n j 0 + total (fullXs n d) (fun x => A x * kraw n j x)) ∧
  total (fullXs n d) (evenA A) = Eh h ((4 : Int)^k) - 1

theorem total_split (s : List Nat) (A : Nat → Int) :
    total s A = total s (evenA A) + total s (oddA A) := by
  rw [← total_add]; apply total_congr; intro x _; unfold evenA oddA; split <;> omega

theorem total_evenXs (n d : Nat) (g : Nat → Int)
    (hz : ∀ x ∈ fullXs n d, ¬ x % 2 = 0 → g x = 0) :
    total (evenXs n d) g = total (fullXs n d) g := by
  unfold evenXs
  generalize fullXs n d = s at hz ⊢
  induction s with
  | nil => rfl
  | cons a s ih =>
    have ih' := ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))
    rw [List.filter_cons]
    by_cases ha : a % 2 = 0
    · simp only [ha, decide_true, ↓reduceIte, total_cons, ih']
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, total_cons, ih',
        hz a (List.mem_cons_self ..) ha, Int.zero_add]

theorem feasible_of_delsarte (n k d h : Nat) (c : LP) (A : Nat → Int)
    (hD : DelsarteH n k d h A) (hcov : coversH n d ((4 : Int)^k) h c = true)
    (hn : c.n = n) (hM : c.M = (4 : Int)^k) (hj : ∀ jz ∈ c.js, jz.1 ≤ n) : Feasible c A := by
  obtain ⟨hA, hsum, hmw, hev⟩ := hD
  simp only [coversH, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcov
  obtain ⟨⟨hlo, hhi⟩, hxs⟩ := hcov
  have hspl := total_split (fullXs n d) A
  unfold Feasible
  rcases hxs with hxs | ⟨hE, hxs⟩
  · rw [hxs, hn, hM]
    exact ⟨hA, hsum, fun jz hjz => hmw jz.1 (hj jz hjz), by omega, by omega⟩
  · rw [hxs, hn, hM]
    -- all odd-weight counts vanish
    have hodd0 : total (fullXs n d) (oddA A) = 0 := by omega
    have hoddnn : ∀ x ∈ fullXs n d, 0 ≤ oddA A x := by
      intro x hx; unfold oddA; split
      · exact Int.le_refl 0
      · exact hA x hx
    have hz := total_zero_of_nonneg _ _ hoddnn hodd0
    have hAz : ∀ x ∈ fullXs n d, ¬ x % 2 = 0 → A x = 0 := by
      intro x hx hxo
      have := hz x hx
      unfold oddA at this
      simp only [hxo, ↓reduceIte] at this
      exact this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      unfold evenXs at hx
      exact hA x (List.mem_filter.mp hx).1
    · rw [total_evenXs n d A hAz]; exact hsum
    · intro jz hjz
      rw [total_evenXs n d _ (fun x hx hxo => by rw [hAz x hx hxo, Int.zero_mul])]
      exact hmw jz.1 (hj jz hjz)
    · rw [total_evenXs n d _ (fun x hx hxo => by unfold evenA; simp only [hxo, ↓reduceIte])]
      omega
    · rw [total_evenXs n d _ (fun x hx hxo => by unfold oddA; simp only [hxo, ↓reduceIte]; exact hAz x hx hxo)]
      omega

theorem cellOK_semantic (n k d : Nat) (cases : List LP) (hc : cellOK n k d cases = true) :
    ∀ h, k - n / 2 ≤ h → h ≤ k → ∀ A, ¬ DelsarteH n k d h A := by
  intro hr h1 h2 A hD
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hcs, hcov⟩ := hc
  have hm : hr ∈ List.range' (k - n / 2) (k + 1 - (k - n / 2)) := by
    simp only [List.mem_range'_1]; omega
  have := hcov hr hm
  simp only [List.any_eq_true] at this
  obtain ⟨c, hcm, hcv⟩ := this
  have := hcs c hcm
  simp only [beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨hok, hn⟩, hM⟩, hj⟩ := this
  exact certOK_sound c hok A (feasible_of_delsarte n k d hr c A hD hcv hn hM hj)

theorem cellExtOK_semantic (n k d : Nat) (cases ext : List LP)
    (hc : cellExtOK n k d cases ext = true) :
    d % 2 = 1 ∧
    (∀ h, k - (n + 1) / 2 ≤ h → h ≤ k → ∀ A, ¬ DelsarteH (n + 1) k (d + 1) h A) ∧
    (∀ h, k - n / 2 ≤ h → h ≤ k → 2 ≤ h → ∀ A, ¬ DelsarteH n k d h A) := by
  simp only [cellExtOK, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨hd, hext⟩, hcs⟩, hcov⟩ := hc
  refine ⟨hd, cellOK_semantic (n + 1) k (d + 1) ext hext, ?_⟩
  intro hr h1 h2 h3 A hD
  simp only [List.all_eq_true] at hcs hcov
  have hm : hr ∈ List.range' (k - n / 2) (k + 1 - (k - n / 2)) := by
    simp only [List.mem_range'_1]; omega
  have := hcov hr hm
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at this
  rcases this with ⟨c, hcm, hcv⟩ | hle
  · have := hcs c hcm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at this
    obtain ⟨⟨⟨hok, hn⟩, hM⟩, hj⟩ := this
    exact certOK_sound c hok A (feasible_of_delsarte n k d hr c A hD hcv hn hM hj)
  · omega
