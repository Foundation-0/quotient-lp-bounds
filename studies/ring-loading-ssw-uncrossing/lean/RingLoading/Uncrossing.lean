import RingLoading.PrefixSuffix

namespace RingLoading

variable {n : Nat}

/-- Edge i runs from i to i+1 modulo n. Equal endpoints give the empty arc. -/
structure Arc (n : Nat) where
  start : Fin n
  stop : Fin n

def cw (a : Arc n) (e : Fin n) : Bool :=
  if a.start.val ≤ a.stop.val then
    decide (a.start.val ≤ e.val ∧ e.val < a.stop.val)
  else decide (a.start.val ≤ e.val ∨ e.val < a.stop.val)

def part (inside : Bool) (d x : Q) := match inside with | true => x | false => d-x

structure Route (n : Nat) where
  arc : Arc n
  demand : Q
  split : Q

def loads (rs : List (Route n)) (e : Fin n) : Q :=
  match rs with
  | [] => 0
  | r :: tail => part (cw r.arc e) r.demand r.split + loads tail e

def traffic (a b : Arc n) (d f x y : Q) (rs : List (Route n)) :=
  loads (⟨a,d,x⟩ :: ⟨b,f,y⟩ :: rs)

def localLoad (i j : Bool) (d f x y r : Q) := part i d x + (part j f y + r)

def increment (i j : Bool) (t : Q) :=
  match i with
  | false => match j with | false => 0 | true => -twice t
  | true => match j with | false => twice t | true => 0

theorem exchangeLaw (i j : Bool) (d f x y r t : Q) :
    localLoad i j d f (x+t) (y-t) r ≃ₚ localLoad i j d f x y r + increment i j t := by
  cases i <;> cases j -- four incidence patterns
  · change d-(x+t) + (f-(y-t) + r) ≃ₚ d-x + (f-y + r) + 0
    balance
  · change d-(x+t) + ((y-t) + r) ≃ₚ d-x + (y + r) + (-twice t)
    balance
  · change (x+t) + (f-(y-t) + r) ≃ₚ x + (f-y + r) + (twice t)
    balance
  · change (x+t) + ((y-t) + r) ≃ₚ x + (y + r) + 0
    balance


variable (a b : Arc n) (d f x y : Q) (rs : List (Route n))

theorem exchange_edge (t : Q) (e : Fin n) :
    traffic a b d f (x+t) (y-t) rs e ≃ₚ
      traffic a b d f x y rs e + increment (cw a e) (cw b e) t :=
  exchangeLaw _ _ _ _ _ _ (loads rs e) _

theorem outside_symdiff (t : Q) (e : Fin n) (h : cw a e = cw b e) :
    traffic a b d f (x+t) (y-t) rs e ≃ₚ traffic a b d f x y rs e := by
  have g := exchange_edge a b d f x y rs t e
  have u : increment (cw a e) (cw b e) t = 0 := by rw [h]; cases cw b e <;> rfl
  rw [u] at g
  exact g

-- For disjoint arcs, reverse the orientation of the second coordinate.
-- The back arc has split f-y, so decreasing it increases y.
def Nested := ∀ e, cw a e = true → cw b e = true
def Disjoint := ∀ e, cw a e = true → cw b e = false

theorem nestedLe (h : Nested a b) {t : Q} (ht : 0 ≤ t) (e : Fin n) :
    traffic a b d f (x+t) (y-t) rs e ≤ traffic a b d f x y rs e := by
  apply trans (exchange_edge a b d f x y rs t e).le
  have g : increment (cw a e) (cw b e) t ≤ 0 := by
    cases u : cw a e with
    | true => rw [h e u]; exact refl 0
    | false =>
      cases cw b e
      · exact refl 0
      · exact negLe (addLe ht ht)
  have result := addLe (refl (traffic a b d f x y rs e)) g
  exact result

theorem reversePart (i : Bool) (v t : Q) :
    part (!i) f ((f-v)-t) ≃ₚ part i f (v+t) := by
  cases i
  · change f-v-t ≃ₚ f-(v+t)
    balance
  · change f-(f-v-t) ≃ₚ v+t
    balance

theorem disjointLaw (i j : Bool) (r t : Q) :
    localLoad i j d f (x+t) (y+t) r ≃ₚ localLoad i j d f x y r + increment i (Bool.not j) t := by
  cases i <;> cases j
  · change d-(x+t) + (f-(y+t) + r) ≃ₚ d-x + (f-y + r) + (-twice t)
    balance
  · change d-(x+t) + ((y+t) + r) ≃ₚ d-x + (y + r) + 0
    balance
  · change (x+t) + (f-(y+t) + r) ≃ₚ x + (f-y + r) + 0
    balance
  · change (x+t) + ((y+t) + r) ≃ₚ x + (y + r) + (twice t)
    balance

theorem disjointLe (h : Disjoint a b) {t : Q} (ht : 0 ≤ t) (e : Fin n) :
    traffic a b d f (x+t) (y+t) rs e ≤ traffic a b d f x y rs e := by
  apply trans (disjointLaw d f x y (cw a e) (cw b e) (loads rs e) t).le
  have g : increment (cw a e) (!(cw b e)) t ≤ 0 := by
    cases u : cw a e with
    | true => rw [h e u]; exact refl 0
    | false =>
      cases cw b e
      · exact negLe (addLe ht ht)
      · exact refl 0
  have result := addLe (refl (traffic a b d f x y rs e)) g
  exact result

def edgeAt (seed : Fin n) (k : Nat) := if h : k < n then (⟨k,h⟩ : Fin n) else seed

def maxLoad (seed : Fin n) (L : Fin n → Q) := peak (fun k => L (edgeAt seed k)) n

theorem maxDominates (seed : Fin n) (L : Fin n → Q) (e : Fin n) :
    L e ≤ maxLoad seed L := by
  have h := lePeak (fun k => L (edgeAt seed k)) (Nat.le_of_lt e.isLt)
  change L (edgeAt seed e.val) ≤ maxLoad seed L at h
  have g : edgeAt seed e.val = e := by
    unfold edgeAt
    split
    · rfl
    · exact False.elim (‹¬ e.val < n› e.isLt)
  rw [g] at h
  exact h

theorem maxMono (seed : Fin n) {L M : Fin n → Q} (h : ∀ e, L e ≤ M e) :
    maxLoad seed L ≤ maxLoad seed M :=
  peakBound fun _ _ => trans (h _) (maxDominates seed M _)

def Interior (v u : Q) := (¬ u ≤ 0) ∧ (¬ v ≤ u)
def Feasible (v u : Q) := 0 ≤ u ∧ u ≤ v

theorem room {v u : Q} (h : Interior v u) : ¬ v-u ≤ 0 :=
  fun g => h.2 (by via g)

theorem positiveMin {p q : Q} (h : ¬ p ≤ 0) (g : ¬ q ≤ 0) : ¬ lo p q ≤ 0 := by
  unfold lo
  split <;> assumption

theorem advance {v u t : Q} (h : Interior v u) (g : 0 ≤ t) (r : t ≤ v-u) :
    Feasible v (u+t) := ⟨addLe (flip h.1) g, by via r⟩

theorem retreat {v u t : Q} (h : Interior v u) (g : 0 ≤ t) (r : t ≤ u) :
    Feasible v (u-t) := ⟨by via r, by via (addLe (flip h.2) g)⟩

def Improves (u v : Q) :=
  Feasible d u ∧ Feasible f v ∧ (u ≃ₚ d ∨ v ≃ₚ 0 ∨ v ≃ₚ f) ∧
  (∀ e, traffic a b d f u v rs e ≤ traffic a b d f x y rs e) ∧
  maxLoad a.start (traffic a b d f u v rs) ≤ maxLoad a.start (traffic a b d f x y rs)

theorem nested_exchange (h : Nested a b) (i : Interior d x) (j : Interior f y) :
    ∃ t, (¬ t ≤ 0) ∧ Improves a b d f x y rs (x+t) (y-t) := by
  let t := lo (d-x) y
  have g := positiveMin (room i) j.1
  have m := nestedLe a b d f x y rs h (flip g)
  refine ⟨t, g, advance i (flip g) (loLeft _ _), retreat j (flip g) (loRight _ _),
    ?_, m, maxMono _ m⟩
  unfold t lo
  split
  · left; balance
  · right; left; balance

theorem disjoint_exchange (h : Disjoint a b) (i : Interior d x) (j : Interior f y) :
    ∃ t, (¬ t ≤ 0) ∧ Improves a b d f x y rs (x+t) (y+t) := by
  let t := lo (d-x) (f-y)
  have g := positiveMin (room i) (room j)
  have m := disjointLe a b d f x y rs h (flip g)
  refine ⟨t, g, advance i (flip g) (loLeft _ _), advance j (flip g) (loRight _ _),
    ?_, m, maxMono _ m⟩
  unfold t lo
  split
  · left; balance
  · right; right; balance
