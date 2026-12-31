import DeepCoarseGraining.Contraction

/-!
# A 12-state chain where cutting at the largest entropy is not optimal

The chain emits an opening symbol, one of four inner symbols, and the matching closing symbol. All
probabilities that occur are powers of `1/2`, so all entropies in bits are rational.
-/

namespace DeepCoarseGraining
namespace Chain

/-- States: `0, 1` openers, `2..5` inner after `0`, `6..9` inner after `1`, `10, 11` closers. -/
def bracket : Chain where
  rows := [[0, 0, 1/4, 1/4, 1/4, 1/4, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1/4, 1/4, 1/4, 1/4, 0, 0]]
    ++ List.replicate 4 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
    ++ List.replicate 4 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    ++ List.replicate 2 [1/2, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  wt := [1/6, 1/6] ++ List.replicate 8 (1/24) ++ [1/6, 1/6]

/-- Visible symbol. The inner symbol does not show which opener came before it. -/
def symbol (s : Nat) : Nat :=
  if s < 6 then s else s - 4

/-- `q` is zero or a power of `1/2`. -/
def dyadic (q : Rat) : Bool := q = 0 || (q.num = 1 && q.den = 2 ^ Nat.log2 q.den)

/-- Entropy in bits of a list of zeros and powers of `1/2`. -/
def bits (l : List Rat) : Rat := (l.map fun q => q * (Nat.log2 q.den : Rat)).sum

/-- Law of three consecutive symbols when the first state is drawn from `S`. -/
def chunk (C : Chain) (S : List Nat) (a b c : Nat) : Rat :=
  (((S.filter (symbol · = a)).map fun i => C.w i *
    (((List.range 12).filter (symbol · = b)).map fun j => C.entry i j *
      (((List.range 12).filter (symbol · = c)).map fun k => C.entry j k).sum).sum).sum) /
    (S.map C.w).sum

/-- All chunk probabilities. -/
def chunks (C : Chain) (S : List Nat) : List Rat :=
  (List.range 8).flatMap fun a => (List.range 8).flatMap fun b => (List.range 8).map (C.chunk S a b)

/-- Law of the next symbol after a state drawn from `S`. -/
def nextLaw (C : Chain) (S : List Nat) : List Rat :=
  (List.range 8).map fun a => ((S.map fun i => C.w i *
    (((List.range 12).filter (symbol · = a)).map (C.entry i)).sum).sum) / (S.map C.w).sum

/-- The largest next-symbol entropy is after an opener: 2 bits, against 1 bit after a closer. After
an inner symbol it is 1 bit. -/
theorem bracket_entropies : bracket.valid = true ∧
    bits (bracket.nextLaw [0]) = 2 ∧ bits (bracket.nextLaw [1]) = 2 ∧
    bits (bracket.nextLaw [2, 6]) = 1 ∧ bits (bracket.nextLaw [10, 11]) = 1 ∧
    (bracket.nextLaw [0] ++ bracket.nextLaw [1] ++ bracket.nextLaw [2, 6] ++
      bracket.nextLaw [10, 11]).all dyadic = true := by
  decide +kernel

/-- Entropy rate: 1 bit per step. -/
theorem bracket_rate :
    bracket.total (fun i => bracket.w i * bits ((List.range 12).map (bracket.entry i))) = 1 := by
  decide +kernel

/-- Cutting after openers: sixteen equal chunks, `4/3` bits per symbol. -/
theorem bracket_cut_open :
    (bracket.chunks [2, 3, 4, 5, 6, 7, 8, 9]).filter (· != 0) = List.replicate 16 (1/16) ∧
    bits (bracket.chunks [2, 3, 4, 5, 6, 7, 8, 9]) / 3 = 4/3 := by
  decide +kernel

/-- Cutting after closers: eight equal chunks, `1` bit per symbol. -/
theorem bracket_cut_close :
    (bracket.chunks [0, 1]).filter (· != 0) = List.replicate 8 (1/8) ∧
    bits (bracket.chunks [0, 1]) / 3 = 1 := by
  decide +kernel

/-- **Excess of the wrong cut**: `1/3` bit per symbol, against zero for the other cut. -/
theorem bracket_excess :
    bits (bracket.chunks [2, 3, 4, 5, 6, 7, 8, 9]) / 3 -
      bracket.total (fun i => bracket.w i * bits ((List.range 12).map (bracket.entry i))) = 1/3 ∧
    bits (bracket.chunks [0, 1]) / 3 -
      bracket.total (fun i => bracket.w i * bits ((List.range 12).map (bracket.entry i))) = 0 := by
  rw [bracket_cut_open.2, bracket_cut_close.2, bracket_rate]; decide +kernel

/-- The two-sided quotient merges the inner symbols without loss. The entropy after an opener drops
to zero, and only closers branch. One more temporal contraction shortens the chain by `3`. The rate
`1` splits into `1/3` for the quotient and `2/3` for the choice inside a block. -/
theorem bracket_quotient : (S1 true bracket).size = 6 ∧ bracket.lossless true = true ∧
    (S1 true bracket).rows.map bits = [0, 0, 0, 0, 1, 1] ∧
    (Tdet (S1 true bracket)).size = 2 ∧ (S1 true bracket).meanLen = 3 ∧
    (S1 true bracket).total (fun i => (S1 true bracket).w i *
      bits ((S1 true bracket).rows.getD i [])) = 1/3 ∧
    (1/3 + (bracket.w 2 * 4 + bracket.w 6 * 4) * bits [1/4, 1/4, 1/4, 1/4] : Rat) = 1 := by
  decide +kernel

end Chain
end DeepCoarseGraining
