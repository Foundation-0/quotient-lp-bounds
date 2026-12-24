import RevPolytope.TightBlocks

/-!
# `F_N = cl(conv(R_N)) = T_N` for every `N`

For `P` in the oriented-subgraph polytope, the largest tight sets partition the vertices. The ports
of the blocks are joined into one choice of arrows that has no directed cycle of length three or
more, uses only positive entries of `P`, and attains every inequality that `P` attains. Moving away
from this 0-1 point makes a new constraint tight, so an induction on the number of slack
constraints writes `P` as a finite convex combination of such points.
-/

namespace RevPolytope

variable {N : Nat}

/-! ## A legal choice through every tight constraint -/

/-- `g` maps `Z` to itself along positive entries, and heights decrease except at loops and mutual
pairs. -/
def LegalOn (P : Mat N) (Z : VSet N) (g : Fin N → Fin N) (h : Fin N → Nat) : Prop :=
  ∀ v, Z v = true → Z (g v) = true ∧ 0 < P v (g v) ∧ (g (g v) = v ∨ h (g v) < h v)

/-- A new part `B`, whose arrows are legal inside `B` or enter `Z`. -/
def LegalPiece (P : Mat N) (Z B : VSet N) (g : Fin N → Fin N) (h : Fin N → Nat) : Prop :=
  ∀ v, B v = true → 0 < P v (g v) ∧
    ((B (g v) = true ∧ (g (g v) = v ∨ h (g v) < h v)) ∨ Z (g v) = true)

theorem LegalOn.extend {P : Mat N} {Z B : VSet N} {g g' : Fin N → Fin N} {h h' : Fin N → Nat}
    (hz : LegalOn P Z g h) (hb : LegalPiece P Z B g' h')
    (hd : ∀ v, B v = true → ¬ Z v = true) :
    ∃ h'', LegalOn P (uni Z B) (fun v => if B v then g' v else g v) h'' := by
  obtain ⟨H, hH⟩ := nat_bound h
  have hZB : ∀ v, Z v = true → ¬ B v = true := fun v h1 h2 => hd v h2 h1
  refine ⟨fun v => if B v then h' v + H + 1 else h v, fun v hv => ?_⟩
  by_cases hB : B v = true
  · obtain ⟨h1, h2⟩ := hb v hB
    simp only [hB, ite_true]
    rcases h2 with ⟨h2, h3⟩ | h2
    · refine ⟨by simp [h2], h1, ?_⟩
      simp only [h2, ite_true]
      rcases h3 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (by omega)
    · refine ⟨by simp [h2], h1, Or.inr ?_⟩
      have h3 := hZB _ h2
      have := hH (g' v)
      simp only [h3]; grind
  · have hZ : Z v = true := by simpa [hB] using hv
    obtain ⟨h1, h2, h3⟩ := hz v hZ
    have h4 := hZB _ h1
    simp only [hB]
    refine ⟨by simp [h1], h2, ?_⟩
    simpa [h4] using h3

/-- The whole vertex set. -/
def full (N : Nat) : VSet N := fun _ => true

/-- If no positive arrow leaves `S`, then `S` contains a loop or a mutual pair. -/
theorem exists_root {P : Mat N} (h : TN P) {S : VSet N} (hS : Ne' S)
    (hcl : ∀ v j, S v = true → ¬ S j = true → ¬ 0 < P v j) :
    ∃ i j, S i = true ∧ S j = true ∧ 0 < P i j ∧ 0 < P j i := by
  apply Classical.byContradiction
  intro hn
  have h1 := h.edges_le hS
  have hP := h.stoch.nonneg
  have h2 : (card S : Rat) ≤ edges P S := by
    rw [card_eq]
    unfold edges
    refine fsum_le fun i => ?_
    by_cases hi : S i = true
    · simp only [hi, ite_true, ← h.stoch.row i]
      refine fsum_le fun j => ?_
      have p1 := hP i j
      by_cases hj : S j = true
      · by_cases hz : 0 < P i j
        · have : ¬ 0 < P j i := fun h => hn ⟨i, j, hi, hj, hz, h⟩
          have : maxRel P i j = true := maxRel_iff.2 (Or.inl (by grind))
          simp only [hj, top, this, Bool.and_self, ite_true]; exact Rat.le_refl
        · have := top_nonneg hP i j
          simp only [hj, Bool.and_self, ite_true]; grind
      · have := hcl i j hi hj
        simp only [hj]; grind
    · simp only [hi]
      exact fsum_nonneg fun j => by simp
  grind

theorem legal_grow {P : Mat N} (h : TN P) {blk : Fin N → VSet N} (hb : Blocks P (full N) blk) :
    ∀ (m : Nat) (Z : VSet N) (g : Fin N → Fin N) (ht : Fin N → Nat), card (full N) - card Z ≤ m →
      LegalOn P Z g ht → Saturated (full N) blk Z → (∀ v, Z v = true → SpansIn P g (blk v)) →
      ∃ g' ht', LegalOn P (full N) g' ht' ∧ ∀ v, SpansIn P g' (blk v) := by
  intro m
  induction m with
  | zero =>
    intro Z g ht hm hr _ hsp
    have : Z = full N := eq_of_sub_card (fun _ _ => rfl) (by omega)
    subst this; exact ⟨g, ht, hr, fun v => hsp v rfl⟩
  | succ m ih =>
    intro Z g ht hm hr hsat hsp
    by_cases hne : ∃ v, ¬ Z v = true
    case neg =>
      have : Z = full N := vset_ext fun v => ⟨fun _ => rfl, fun _ => by
        apply Classical.byContradiction; intro h; exact hne ⟨v, h⟩⟩
      subst this; exact ⟨g, ht, hr, fun v => hsp v rfl⟩
    have hP := h.stoch.nonneg
    -- it is enough to exhibit a legal union of blocks
    have key : ∀ (B : VSet N) (gB : Fin N → Fin N) (hB : Fin N → Nat), Ne' B →
        (∀ v, B v = true → ¬ Z v = true) → Saturated (full N) blk B → LegalPiece P Z B gB hB →
        (∀ v, B v = true → SpansIn P gB (blk v)) →
        ∃ g' ht', LegalOn P (full N) g' ht' ∧ ∀ v, SpansIn P g' (blk v) := by
      intro B gB hB hBne hdis hBsat hleg hBsp
      obtain ⟨h'', hr'⟩ := hr.extend hleg hdis
      refine ih (uni Z B) _ h'' ?_ hr' (hsat.uni hBsat) fun w hw => ?_
      · obtain ⟨b, hb'⟩ := hBne
        have c1 : card Z < card (uni Z B) :=
          card_lt (fun i hi => by simp [hi]) ⟨b, by simp [hb'], by simpa using hdis b hb'⟩
        have c2 := card_sub (A := uni Z B) (B := full N) fun _ _ => rfl
        omega
      · by_cases hwB : B w = true
        · exact (hBsp w hwB).congr fun x hx => by
            simp [hb.sub_of_sat hBsat rfl hwB x hx]
        · have hwZ : Z w = true := by simpa [hwB] using hw
          refine (hsp w hwZ).congr fun x hx => ?_
          have hx' := hb.sub_of_sat hsat rfl hwZ x hx
          have : ¬ B x = true := fun h => hdis x h hx'
          simp [this]
    -- one block attached through a port `(i, j)` with `j` in `Z`, or in the block
    have one : ∀ i j, ¬ Z i = true → Port P (blk i) i j → (Z j = true ∨ blk i j = true) →
        ∃ g' ht', LegalOn P (full N) g' ht' ∧ ∀ v, SpansIn P g' (blk v) := by
      intro i j hi hport hj
      obtain ⟨gB, hB, hrB, hsB⟩ := hb.good i rfl i j hport
      refine key (blk i) gB hB ⟨i, hb.self i rfl⟩ (hsat i rfl hi) (hb.sat_blk rfl)
        (fun v hv => ⟨hrB.support hP hport.2.1 hv, ?_⟩) fun v hv => by
          rw [hb.same i rfl v hv]; exact hsB
      by_cases hvi : v = i
      · subst hvi
        rw [hrB.target]
        rcases hj with hj | hj
        · exact Or.inr hj
        · refine Or.inl ⟨hj, Or.inl ?_⟩
          by_cases hjv : j = v
          · subst hjv; exact hrB.target
          · exact hrB.pair hj hjv
      · have := hrB.step v hv hvi
        exact Or.inl ⟨this.1, Or.inr this.2.1⟩
    by_cases hout : ∃ v j, ¬ Z v = true ∧ Z j = true ∧ 0 < P v j
    · obtain ⟨v, j, h1, h2, h3⟩ := hout
      exact one v j h1 ⟨hb.self v rfl, h3, fun h4 _ => absurd h2 (hsat v rfl h1 j h4)⟩ (Or.inl h2)
    · obtain ⟨i, j, h1, h2, h3, h4⟩ := exists_root h (S := fun v => !Z v)
        (let ⟨v, hv⟩ := hne; ⟨v, by simpa using hv⟩)
        fun v j h1 h2 h3 => hout ⟨v, j, by simpa using h1, by simpa using h2, h3⟩
      have h1 : ¬ Z i = true := by simpa using h1
      have h2 : ¬ Z j = true := by simpa using h2
      by_cases hsame : blk i j = true
      · exact one i j h1 ⟨hb.self i rfl, h3, fun _ _ => h4⟩ (Or.inr hsame)
      · -- two blocks joined by a mutual pair
        have hdis := hb.sat_blk (v := i) rfl j rfl hsame
        have hsame' : ¬ blk j i = true := fun h => hdis i h (hb.self i rfl)
        obtain ⟨g1, k1, hr1, hs1⟩ := hb.good i rfl i j
          ⟨hb.self i rfl, h3, fun h _ => absurd h hsame⟩
        obtain ⟨g2, k2, hr2, hs2⟩ := hb.good j rfl j i
          ⟨hb.self j rfl, h4, fun h _ => absurd h hsame'⟩
        refine key (uni (blk i) (blk j)) (fun v => if blk j v then g2 v else g1 v)
          (fun v => if blk j v then k2 v else k1 v) ⟨i, by simp [hb.self i rfl]⟩
          (fun v hv => ?_) ((hb.sat_blk rfl).uni (hb.sat_blk rfl)) (fun v hv => ?_) fun v hv => ?_
        · rcases uni_iff.1 hv with h | h
          · exact hsat i rfl h1 v h
          · exact hsat j rfl h2 v h
        · by_cases hvj : blk j v = true
          · simp only [hvj, ite_true]
            refine ⟨hr2.support hP h4 hvj, Or.inl ?_⟩
            by_cases hv0 : v = j
            · subst hv0
              rw [hr2.target]
              exact ⟨by simp [hb.self i rfl], Or.inl (by simp [hsame', hr1.target])⟩
            · have := hr2.step v hvj hv0
              exact ⟨by simp [this.1], Or.inr (by simp only [this.1, ite_true]; exact this.2.1)⟩
          · have hvi : blk i v = true := by simpa [hvj] using hv
            simp only [hvj]
            refine ⟨hr1.support hP h3 hvi, Or.inl ?_⟩
            by_cases hv0 : v = i
            · subst hv0
              have e := hr1.target
              have e2 := hb.self j rfl
              simp [e, e2, hr2.target]
            · have := hr1.step v hvi hv0
              have h5 : ¬ blk j (g1 v) = true := fun h => hdis _ h this.1
              simp [this.1, h5, this.2.1]
        · by_cases hvj : blk j v = true
          · rw [hb.same j rfl v hvj]
            exact hs2.congr fun x hx => by simp [hx]
          · have hvi : blk i v = true := by simpa [hvj] using hv
            rw [hb.same i rfl v hvi]
            refine hs1.congr fun x hx => ?_
            have : ¬ blk j x = true := fun h => hdis x h hx
            simp [this]

/-- **A forestal choice on the minimal face of `P`.** It uses positive entries only and spans every
tight set. -/
theorem exists_face_choice {P : Mat N} (h : TN P) : ∃ g : Fin N → Fin N, Forestal g ∧
    (∀ v, 0 < P v (g v)) ∧ ∀ W, Tight P W → SpansIn P g W := by
  obtain ⟨blk, hblk⟩ := Classical.axiomOfChoice fun v =>
    exists_maxTight h (R := full N) (v := v) rfl
  have hb : Blocks P (full N) blk := by
    refine ⟨fun v _ => (hblk v).2.2.1, fun _ _ _ _ => rfl,
      fun v _ => tight_good h _ _ (Nat.le_refl _) (hblk v).1, fun v _ w hw => ?_⟩
    have s1 : Sub (blk v) (blk w) := (hblk w).2.2.2 _ (hblk v).1 (fun _ _ => rfl) hw
    have s2 : Sub (blk w) (blk v) := (hblk v).2.2.2 _ (hblk w).1 (fun _ _ => rfl)
      (s1 v (hblk v).2.2.1)
    exact eq_of_sub_card s2 (card_sub s1)
  obtain ⟨g, ht, hleg, hsp⟩ := legal_grow h hb _ (fun _ => false) id (fun _ => 0)
    (Nat.le_refl _) (fun _ h => Bool.noConfusion h) (fun _ _ _ _ _ h => Bool.noConfusion h)
    fun _ h => Bool.noConfusion h
  refine ⟨g, forestal_of_cert fun v => (hleg v rfl).2.2, fun v => (hleg v rfl).2.1,
    fun W hW => ?_⟩
  obtain ⟨w, hw⟩ := hW.1
  have hsub := (hblk w).2.2.2 W hW (fun _ _ => rfl) hw
  exact ⟨fun W' h1 h2 => (hsp w).1 W' (fun v hv => hsub v (h1 v hv)) h2,
    fun v h1 h2 => (hsp w).2 v (hsub v h1) (hsub _ h2)⟩

/-- Every active oriented-subgraph inequality of `P` is attained by the face choice. -/
theorem face_choice_score {P : Mat N} (h : TN P) {g : Fin N → Fin N} (hpos : ∀ v, 0 < P v (g v))
    (hsp : ∀ W, Tight P W → SpansIn P g W) {E : Rel N} (hE : Oriented E) {U : VSet N}
    (hU : Ne' U) (he : score E U P = (card U : Rat) - 1) :
    score E U (det g) = (card U : Rat) - 1 := by
  have hP := h.stoch.nonneg
  -- on each pair the oriented weight is at most the larger entry
  have hterm : ∀ i j, (if U i && U j && E i j then P i j else 0) +
      (if U j && U i && E j i then P j i else 0) ≤
      (if U i && U j then top P i j else 0) + (if U j && U i then top P j i else 0) := by
    intro i j
    have p1 := hP i j
    have p2 := hP j i
    by_cases hi : U i = true <;> by_cases hj : U j = true <;> simp only [hi, hj] <;> try simp
    by_cases hij : i = j
    · subst hij
      have : E i i = false := by
        apply Classical.byContradiction; intro hn
        have := hE i i (by simpa using hn); simp_all
      simp [this, top_self]
    · rw [top_add hij]
      have e1 := hE i j
      by_cases h1 : E i j = true
      · simp [h1, e1 h1]; split <;> grind
      · by_cases h2 : E j i = true <;> simp [h1, h2] <;> split <;> grind
  have hT : Tight P U := by
    refine ⟨hU, ?_⟩
    have h1 := h.edges_le hU
    have h2 : score E U P ≤ edges P U := fsum_symm_le hterm
    grind
  obtain ⟨hs, hw⟩ := hsp U hT
  -- equality holds on every pair
  have hpair : ∀ i j, (if U i && U j && E i j then P i j else 0) +
      (if U j && U i && E j i then P j i else 0) =
      (if U i && U j then top P i j else 0) + (if U j && U i then top P j i else 0) := by
    have tot : ∑ i, ∑ j, ((if U i && U j then top P i j else 0) +
          (if U j && U i then top P j i else 0)) ≤
        ∑ i, ∑ j, ((if U i && U j && E i j then P i j else 0) +
          (if U j && U i && E j i then P j i else 0)) := by
      simp only [sum_add]
      rw [← fsum_swap (fun i j => if U i && U j then top P i j else 0),
        ← fsum_swap (fun i j => if U i && U j && E i j then P i j else 0)]
      have e1 : ∑ i, ∑ j, (if U i && U j && E i j then P i j else 0) = (card U : Rat) - 1 := he
      have e2 : ∑ i, ∑ j, (if U i && U j then top P i j else 0) = (card U : Rat) - 1 := hT.2
      rw [e1, e2]; exact Rat.le_refl
    intro i j
    have a := sum_eq_forall (fun i _ => fsum_le (hterm i)) tot i (mem_fin i)
    exact sum_eq_forall (fun j _ => hterm i j) (Std.le_of_eq a.symm) j (mem_fin j)
  rw [← hs U (fun _ h => h) hT]
  refine fsum_symm_congr fun i j => ?_
  by_cases hi : U i = true
  case neg => simp [hi]
  by_cases hj : U j = true
  case neg => simp [hj]
  have hp := hpair i j
  by_cases hij : i = j
  · subst hij
    have : E i i = false := by
      apply Classical.byContradiction; intro hn
      have := hE i i (by simpa using hn); simp_all
    simp [this, top_self]
  simp only [hi, hj, Bool.and_self, Bool.true_and, ite_true] at hp ⊢
  rw [top_det hij]
  rw [top_add hij] at hp
  have p1 := hP i j
  have p2 := hP j i
  have e1 := hE i j
  -- an unselected chosen arrow has a selected mutual partner
  have k1 : g i = j → ¬ E i j = true → E j i = true ∧ g j = i := by
    intro hg hn
    have hq := hpos i; rw [hg] at hq
    by_cases h2 : E j i = true
    · refine ⟨h2, ?_⟩
      have := hw i hi (by rw [hg]; exact hj) (by rw [hg]; exact fun h => hij h.symm)
      rw [hg] at this
      refine this ?_
      simp [hn, h2] at hp; split at hp <;> grind
    · simp [hn, h2] at hp; split at hp <;> grind
  have k2 : g j = i → ¬ E j i = true → E i j = true ∧ g i = j := by
    intro hg hn
    have hq := hpos j; rw [hg] at hq
    by_cases h2 : E i j = true
    · refine ⟨h2, ?_⟩
      have := hw j hj (by rw [hg]; exact hi) (by rw [hg]; exact hij)
      rw [hg] at this
      refine this ?_
      simp [hn, h2] at hp; split at hp <;> grind
    · simp [hn, h2] at hp; split at hp <;> grind
  unfold det
  by_cases h1 : E i j = true
  · have h2 := e1 h1
    by_cases a1 : g i = j <;> by_cases a2 : g j = i <;> simp [h1, h2, a1, a2] <;>
      first | grind | (exfalso; exact a1 (k2 a2 (by simp [h2])).2)
  · by_cases h2 : E j i = true
    · by_cases a1 : g i = j <;> by_cases a2 : g j = i <;> simp [h1, h2, a1, a2] <;>
        first | grind | (exfalso; exact a2 (k1 a1 h1).2)
    · by_cases a1 : g i = j
      · exact absurd (k1 a1 h1).1 h2
      · by_cases a2 : g j = i
        · exact absurd (k2 a2 h2).1 h1
        · simp [h1, h2, a1, a2]; grind

/-! ## Peeling 0-1 points -/

/-- Values that respect two-point averages. -/
def Affine (L : Mat N → Rat) : Prop := ∀ (t : Rat) (P Q R : Mat N),
  (∀ i j, R i j = t * P i j + (1 - t) * Q i j) → L R = t * L P + (1 - t) * L Q

/-- **Peeling.** Suppose a polytope is given by finitely many affine constraints that include
nonnegativity of the entries, and each of its points has a companion in `A` that attains all
constraints the point attains. Then each point is a finite convex combination of points of `A`. -/
theorem peel {A : Mat N → Prop} (Cs : List (Mat N → Rat)) (haff : ∀ c, c ∈ Cs → Affine c)
    (hent : ∀ i j, (fun M : Mat N => M i j) ∈ Cs)
    (hface : ∀ P : Mat N, (∀ i, ∑ j, P i j = 1) → (∀ c, c ∈ Cs → 0 ≤ c P) →
      ∃ Y, A Y ∧ (∀ i, ∑ j, Y i j = 1) ∧ ∀ c, c ∈ Cs → 0 ≤ c Y ∧ (c P = 0 → c Y = 0)) :
    ∀ (m : Nat) (P : Mat N), (Cs.filter fun c => decide (0 < c P)).length ≤ m →
      (∀ i, ∑ j, P i j = 1) → (∀ c, c ∈ Cs → 0 ≤ c P) → Conv A P := by
  -- once `P` dominates its companion, they are equal
  have done : ∀ P Y : Mat N, A Y → (∀ i, ∑ j, P i j = 1) → (∀ i, ∑ j, Y i j = 1) →
      (∀ i j, Y i j ≤ P i j) → Conv A P := by
    intro P Y hA h1 h2 hle
    have : P = Y := funext fun i => funext fun j =>
      (sum_eq_forall (fun j _ => hle i j) (by rw [h1, h2]; exact Rat.le_refl) j (mem_fin j)).symm
    subst this; exact Conv.of_mem hA
  intro m
  induction m with
  | zero =>
    intro P hm hrow hP
    obtain ⟨Y, hA, hY, hc⟩ := hface P hrow hP
    refine done P Y hA hrow hY fun i j => ?_
    have h1 : ¬ 0 < P i j := fun hn => by
      have : (fun M : Mat N => M i j) ∈ Cs.filter fun c => decide (0 < c P) :=
        List.mem_filter.2 ⟨hent i j, by simpa using hn⟩
      have := List.length_pos_of_mem this; omega
    have h2 : 0 ≤ P i j := hP _ (hent i j)
    have h3 : P i j = 0 → Y i j = 0 := (hc _ (hent i j)).2
    have := h3 (by grind); grind
  | succ m ih =>
    intro P hm hrow hP
    obtain ⟨Y, hA, hY, hc⟩ := hface P hrow hP
    by_cases hdom : ∀ i j, Y i j ≤ P i j
    · exact done P Y hA hrow hY hdom
    -- otherwise walk away from `Y` until a new constraint is attained
    obtain ⟨i, hdom⟩ := Classical.not_forall.1 hdom
    obtain ⟨j, hdom⟩ := Classical.not_forall.1 hdom
    have hij0 : 0 ≤ P i j := hP _ (hent i j)
    have hmem : (fun M : Mat N => M i j) ∈ Cs.filter fun c => decide (0 < c Y) :=
      List.mem_filter.2 ⟨hent i j, by simp; grind⟩
    obtain ⟨c₀, hc₀, hmin⟩ := exists_min (Cs.filter fun c => decide (0 < c Y))
      (List.ne_nil_of_mem hmem) fun c => c P / c Y
    obtain ⟨hc₀C, hc₀Y⟩ := List.mem_filter.1 hc₀
    have hc₀Y : 0 < c₀ Y := by simpa using hc₀Y
    have hc₀P : 0 < c₀ P := by
      have h1 := hP c₀ hc₀C
      have h2 := (hc c₀ hc₀C).2
      grind
    have hs0 : 0 < c₀ P / c₀ Y := div_pos' hc₀P hc₀Y
    have hs1 : c₀ P / c₀ Y < 1 := by
      have h1 := hmin _ hmem
      have h2 : P i j / Y i j < 1 := by rw [div_lt_iff' (by grind)]; grind
      grind
    have hsY : c₀ P / c₀ Y * c₀ Y = c₀ P := by grind
    generalize c₀ P / c₀ Y = s at *
    let R : Mat N := fun i j => (P i j - s * Y i j) / (1 - s)
    have hmix : ∀ i j, P i j = s * Y i j + (1 - s) * R i j := fun i j => by
      show _ = s * Y i j + (1 - s) * ((P i j - s * Y i j) / (1 - s)); grind
    have hcR : ∀ c, c ∈ Cs → (1 - s) * c R = c P - s * c Y := fun c hcC => by
      have := haff c hcC s Y R P hmix; grind
    have hpos : 0 < 1 - s := by grind
    have hR : ∀ c, c ∈ Cs → 0 ≤ c R := by
      intro c hcC
      have h1 := hcR c hcC
      have h2 : 0 ≤ c P - s * c Y := by
        by_cases hcY : 0 < c Y
        · have h3 := hmin c (List.mem_filter.2 ⟨hcC, by simpa using hcY⟩)
          rw [le_div_iff' hcY] at h3; grind
        · have h3 := (hc c hcC).1
          have h4 := hP c hcC
          have : c Y = 0 := by grind
          rw [this]; grind
      have h3 : c R = (c P - s * c Y) / (1 - s) := by grind
      rw [h3]; exact div_nonneg' h2 (by grind)
    refine Conv.mix (Conv.of_mem hA) (ih R ?_ ?_ hR) (Rat.le_of_lt hs0) (Rat.le_of_lt hs1) hmix
    · -- fewer slack constraints
      have h1 : ∀ c, c ∈ Cs → 0 < c R → 0 < c P := by
        intro c hcC hn
        apply Classical.byContradiction
        intro h0
        have h2 : c P = 0 := by have := hP c hcC; grind
        have h3 := (hc c hcC).2 h2
        have h4 := hcR c hcC
        rw [h2, h3] at h4
        have := Rat.mul_pos hpos hn; grind
      have h2 : ¬ 0 < c₀ R := by
        intro hn
        have h3 := hcR c₀ hc₀C
        have := Rat.mul_pos hpos hn; grind
      have hlt : ∀ l : List (Mat N → Rat), (∀ c, c ∈ l → 0 < c R → 0 < c P) → c₀ ∈ l →
          (l.filter fun c => decide (0 < c R)).length <
            (l.filter fun c => decide (0 < c P)).length := by
        have hle : ∀ l : List (Mat N → Rat), (∀ c, c ∈ l → 0 < c R → 0 < c P) →
            (l.filter fun c => decide (0 < c R)).length ≤
              (l.filter fun c => decide (0 < c P)).length := by
          intro l
          induction l with
          | nil => intro _; exact Nat.le_refl _
          | cons a l ihl =>
            intro hl
            have a1 := ihl fun c hc => hl c (by simp [hc])
            have a2 := hl a (by simp)
            by_cases b1 : 0 < a R
            · simp [b1, a2 b1]; exact a1
            · by_cases b2 : 0 < a P <;> simp [b1, b2] <;> omega
        intro l
        induction l with
        | nil => intro _ h; simp at h
        | cons a l ihl =>
          intro hl hmem
          have hl' : ∀ c, c ∈ l → 0 < c R → 0 < c P := fun c hc => hl c (by simp [hc])
          rcases List.mem_cons.1 hmem with rfl | hmem
          · have := hle l hl'
            simp [h2, hc₀P]; omega
          · have a1 := ihl hl' hmem
            have a2 := hl a (by simp)
            by_cases b1 : 0 < a R
            · simp [b1, a2 b1]; exact a1
            · by_cases b2 : 0 < a P <;> simp [b1, b2] <;> omega
      have := hlt Cs h1 hc₀C
      omega
    · intro i
      show ∑ j, (P i j - s * Y i j) / (1 - s) = 1
      rw [sum_div, sum_sub, sum_mul_left, hrow, hY]; grind

/-! ## The finite list of constraints -/

/-- All maps from `Fin n` to a finite list of values. -/
def funs {α : Type} : (n : Nat) → List α → List (Fin n → α)
  | 0, _ => [fun i => i.elim0]
  | n + 1, l => l.flatMap fun a => (funs n l).map fun f => Fin.cases a f

theorem mem_funs {α : Type} : ∀ {n : Nat} {l : List α} (f : Fin n → α), (∀ i, f i ∈ l) →
    f ∈ funs n l
  | 0, _, f, _ => by simp only [funs, List.mem_singleton]; funext i; exact i.elim0
  | n + 1, l, f, h => by
    simp only [funs, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, h 0, fun i => f i.succ, mem_funs _ fun i => h i.succ, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem mem_vsets (U : VSet N) : U ∈ funs N [false, true] :=
  mem_funs U fun i => by cases U i <;> simp

theorem mem_rels (E : Rel N) : E ∈ funs N (funs N [false, true]) :=
  mem_funs E fun i => mem_vsets (E i)

theorem score_affine (E : Rel N) (U : VSet N) : Affine (score E U) := by
  intro t P Q R h
  unfold score
  rw [← sum_mul_left, ← sum_mul_left, ← sum_add]
  refine fsum_congr fun i => ?_
  rw [← sum_mul_left, ← sum_mul_left, ← sum_add]
  refine fsum_congr fun j => ?_
  split
  · exact h i j
  · grind

open Classical in
/-- The slacks of `T_N`: entries, and `|U| - 1` minus each oriented score. -/
noncomputable def slacks (N : Nat) : List (Mat N → Rat) :=
  ((List.finRange N).flatMap fun i => (List.finRange N).map fun j => fun M : Mat N => M i j) ++
  ((funs N (funs N [false, true])).flatMap fun E => (funs N [false, true]).flatMap fun U =>
    if Oriented E ∧ Ne' U then [fun M : Mat N => (card U : Rat) - 1 - score E U M] else [])

theorem mem_slacks {c : Mat N → Rat} : c ∈ slacks N ↔ (∃ i j, c = fun M => M i j) ∨
    ∃ E U, Oriented E ∧ Ne' U ∧ c = fun M => (card U : Rat) - 1 - score E U M := by
  simp only [slacks, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (⟨i, j, h⟩ | ⟨E, _, U, _, h⟩)
    · exact Or.inl ⟨i, j, h.symm⟩
    · split at h
      · next hc => exact Or.inr ⟨E, U, hc.1, hc.2, by simpa using h⟩
      · simp at h
  · rintro (⟨i, j, h⟩ | ⟨E, U, h1, h2, h⟩)
    · exact Or.inl ⟨i, j, h.symm⟩
    · exact Or.inr ⟨E, mem_rels E, U, mem_vsets U, by simp [h1, h2, h]⟩

theorem TN_of_slacks {P : Mat N} (hrow : ∀ i, ∑ j, P i j = 1)
    (h : ∀ c, c ∈ slacks N → 0 ≤ c P) : TN P where
  stoch := ⟨fun i j => h _ (mem_slacks.2 (Or.inl ⟨i, j, rfl⟩)), hrow⟩
  le E U hE hU := by
    have := h _ (mem_slacks.2 (Or.inr ⟨E, U, hE, hU, rfl⟩))
    grind

theorem slacks_of_TN {P : Mat N} (h : TN P) : ∀ c, c ∈ slacks N → 0 ≤ c P := by
  intro c hc
  rcases mem_slacks.1 hc with ⟨i, j, rfl⟩ | ⟨E, U, hE, hU, rfl⟩
  · exact h.stoch.nonneg i j
  · have := h.le E U hE hU
    show 0 ≤ (card U : Rat) - 1 - score E U P; grind

/-- **Integrality.** Every point of the oriented-subgraph polytope is a finite rational convex
combination of 0-1 matrices of maps without directed cycles of length three or more. -/
theorem TN_subset_FN {P : Mat N} (h : TN P) : FN P := by
  refine peel (slacks N) (fun c hc => ?_) (fun i j => mem_slacks.2 (Or.inl ⟨i, j, rfl⟩))
    (fun P hrow hP => ?_) _ P (Nat.le_refl _) h.stoch.row (slacks_of_TN h)
  · rcases mem_slacks.1 hc with ⟨i, j, rfl⟩ | ⟨E, U, hE, hU, rfl⟩
    · intro t P Q R h; exact h i j
    · intro t P Q R h
      show (card U : Rat) - 1 - score E U R = t * ((card U : Rat) - 1 - score E U P) +
        (1 - t) * ((card U : Rat) - 1 - score E U Q)
      rw [score_affine E U t P Q R h]; grind
  · have hT := TN_of_slacks hrow hP
    obtain ⟨g, hg, hpos, hsp⟩ := exists_face_choice hT
    refine ⟨det g, ⟨g, hg, rfl⟩, (det_stoch g).row, fun c hc => ⟨slacks_of_TN (det_TN hg) c hc,
      fun h0 => ?_⟩⟩
    rcases mem_slacks.1 hc with ⟨i, j, rfl⟩ | ⟨E, U, hE, hU, rfl⟩
    · have h0 : P i j = 0 := h0
      show det g i j = 0
      unfold det
      split
      · next he => have := hpos i; rw [he, h0] at this; grind
      · rfl
    · have h0 : (card U : Rat) - 1 - score E U P = 0 := h0
      show (card U : Rat) - 1 - score E U (det g) = 0
      rw [face_choice_score hT hpos hsp hE hU (by grind)]; grind

/-! ## The main theorem -/

/-- `F_N = T_N` for every finite `N`. -/
theorem FN_iff_TN {P : Mat N} : FN P ↔ TN P := ⟨FN_subset_TN, TN_subset_FN⟩

/-- `cl(conv(R_N)) = T_N` for every finite `N`. -/
theorem closure_iff_TN {P : Mat N} : Cl (Conv Reversible) P ↔ TN P :=
  ⟨closure_subset_TN, fun h =>
    (FN_subset_closure (TN_subset_FN h)).mono fun _ hQ => hQ.mono fun _ h => h.reversible⟩

/-- Strictly positive reversible matrices have the same closed convex hull. -/
theorem pos_closure_iff_TN {P : Mat N} : Cl (Conv PosReversible) P ↔ TN P :=
  ⟨fun h => closure_subset_TN (h.mono fun _ hQ => hQ.mono fun _ h => h.reversible),
    fun h => FN_subset_closure (TN_subset_FN h)⟩

/-- **The reversible-mixture polytope.** For every `N`, the forest polytope, the closed convex hull
of the reversible stochastic matrices, and the oriented-subgraph polytope are equal. -/
theorem reversible_mixture_polytope (N : Nat) (P : Mat N) :
    (FN P ↔ Cl (Conv Reversible) P) ∧ (Cl (Conv Reversible) P ↔ TN P) :=
  ⟨FN_iff_TN.trans closure_iff_TN.symm, closure_iff_TN⟩

/-- A 0-1 matrix lies in the polytope exactly when its map is forestal. -/
theorem det_TN_iff {f : Fin N → Fin N} : TN (det f) ↔ Forestal f := by
  refine ⟨fun h => ?_, det_TN⟩
  obtain ⟨g, hg, hpos, _⟩ := exists_face_choice h
  have : f = g := funext fun v => by
    have := hpos v
    unfold det at this
    split at this
    · assumption
    · exact absurd this (by decide)
  rw [this]; exact hg

/-- Each forestal 0-1 matrix is a vertex: it is no proper average of stochastic matrices. -/
theorem det_extreme (f : Fin N → Fin N) {P Q : Mat N} (hP : Stoch P) (hQ : Stoch Q) {t : Rat}
    (h0 : 0 < t) (h1 : t < 1) (h : ∀ i j, det f i j = t * P i j + (1 - t) * Q i j) :
    P = det f ∧ Q = det f := by
  have key : ∀ M : Mat N, Stoch M → (∀ i j, j ≠ f i → M i j = 0) → M = det f := by
    intro M hM hz
    funext i j
    have hs : ∑ j, M i j = M i (f i) := by
      rw [← fsum_single (f i) (M i)]
      refine fsum_congr fun j => ?_
      by_cases hj : j = f i
      · simp [hj]
      · simp [hj, hz i j hj]
    rw [hM.row i] at hs
    unfold det
    by_cases hj : f i = j
    · subst hj; simp [← hs]
    · simp [hj, hz i j (fun h => hj h.symm)]
  have hz : ∀ i j, j ≠ f i → P i j = 0 ∧ Q i j = 0 := by
    intro i j hj
    have e := h i j
    have : det f i j = 0 := by simp [det, Ne.symm hj]
    rw [this] at e
    have p := hP.nonneg i j
    have q := hQ.nonneg i j
    have e1 := Rat.mul_nonneg (Rat.le_of_lt h0) p
    have e2 := Rat.mul_nonneg (a := 1 - t) (by grind) q
    constructor
    · rcases Rat.mul_eq_zero.1 (show t * P i j = 0 by grind) with h | h <;> grind
    · rcases Rat.mul_eq_zero.1 (show (1 - t) * Q i j = 0 by grind) with h | h <;> grind
  exact ⟨key P hP fun i j hj => (hz i j hj).1, key Q hQ fun i j hj => (hz i j hj).2⟩

/-- **The extreme points of `T_N` are exactly the forestal 0-1 matrices.** -/
theorem extreme_iff {V : Mat N} : (TN V ∧ ∀ P Q : Mat N, TN P → TN Q → ∀ t : Rat, 0 < t → t < 1 →
    (∀ i j, V i j = t * P i j + (1 - t) * Q i j) → P = V ∧ Q = V) ↔
    ∃ f, Forestal f ∧ V = det f := by
  constructor
  · intro ⟨hV, hext⟩
    obtain ⟨g, hg, hpos, hsp⟩ := exists_face_choice hV
    obtain ⟨l, hl, h1, hP⟩ := TN_subset_FN hV
    -- some generator has positive weight; the rest averages to a point of the polytope
    clear hpos hsp hg g
    induction l generalizing V with
    | nil => simp at h1
    | cons x l ih =>
      obtain ⟨w, M⟩ := x
      obtain ⟨hw, f, hf, hM⟩ := hl (w, M) (by simp)
      simp only at hw hM
      simp only [sum_cons] at h1 hP
      have hw1 : 0 ≤ sum l fun x => x.1 := sum_nonneg fun x hx => (hl x (by simp [hx])).1
      by_cases c0 : w = 0
      · refine ih hV hext (fun x hx => hl x (by simp [hx])) (by rw [c0] at h1; grind)
          fun i j => ?_
        rw [hP, c0]; grind
      · have hw0 : 0 < w := by grind
        refine ⟨f, hf, ?_⟩
        by_cases c1 : w = 1
        · funext i j
          have hz : ∀ x, x ∈ l → x.1 = 0 := by
            have h0 : sum l (fun x => x.1) = 0 := by grind
            intro x hx
            have := le_sum (l := l) (f := fun x => x.1) (fun x hx => (hl x (by simp [hx])).1) hx
            have := (hl x (by simp [hx])).1
            grind
          have : (sum l fun x => x.1 * x.2 i j) = 0 :=
            (sum_congr fun x hx => by rw [hz x hx]; grind).trans (sum_zero l)
          rw [hP, this, c1, hM]; grind
        · have hw2 : w < 1 := by grind
          let Q : Mat N := fun i j => (sum l fun x => x.1 * x.2 i j) / (1 - w)
          have hQ : FN Q := by
            refine ⟨l.map fun x => (x.1 / (1 - w), x.2), ?_, ?_, fun i j => ?_⟩
            · intro y hy
              obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
              obtain ⟨a, b⟩ := hl x (by simp [hx])
              exact ⟨div_nonneg' a (by grind), b⟩
            · rw [sum_map]; simp only [sum_div]
              have : (sum l fun x => x.1) = 1 - w := by grind
              rw [this]; exact Rat.mul_inv_cancel _ (by grind)
            · rw [sum_map]
              show (sum l fun x => x.1 * x.2 i j) / (1 - w) = _
              rw [← sum_div]; exact sum_congr fun x _ => by grind
          have := hext (det f) Q (det_TN hf) (FN_subset_TN hQ) w hw0 hw2 fun i j => by
            rw [hP, hM]
            show _ = w * det f i j + (1 - w) * ((sum l fun x => x.1 * x.2 i j) / (1 - w))
            grind
          exact this.1.symm
  · rintro ⟨f, hf, rfl⟩
    exact ⟨det_TN hf, fun P Q hP hQ t h0 h1 h => det_extreme f hP.stoch hQ.stoch h0 h1 h⟩

end RevPolytope
