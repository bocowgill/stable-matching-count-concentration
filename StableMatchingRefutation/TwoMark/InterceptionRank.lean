module

public import StableMatchingRefutation.TwoMark.Interception
public import StableMatchingRefutation.TwoMark.PairForced

/-! # The rank interception event is exactly the free-cell rectangle -/

@[expose] public section

open MeasureTheory Set StableMarriage

namespace StableMatchingRefutation

/-- For a tie-free score array, the actual rank interception test is precisely membership
in the open rectangle of the split free array. No stability hypothesis is necessary. -/
theorem rankInterception_iff_offSpouseInterceptor {n : ℕ} (A B : Matching n)
    (x : ScoreProfile n) (ht : ∀ row, Function.Injective (x row)) (i j : Fin n) :
    RankInterception (profileOfScores x) A B i j ↔
      (splitTwoMatchingScores A B x).2 ∈
        offSpouseInterceptor (splitTwoMatchingScores A B x).1 (i, j) := by
  unfold offSpouseInterceptor
  split
  next h =>
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hr
    rcases h with h | h
    · exact hr.off_spouses.1 h
    · exact hr.off_spouses.2 h
  next h =>
    simp only [RankInterception, profileOfScores, rankPermutation_lt_iff (ht _),
      mem_ofPred_eq, mem_prod, mem_Ioo, splitTwoMatchingScores_offSpouse_apply,
      jointManSpouseScoreRight_split, jointManSpouseScoreLeft_split,
      jointWomanSpouseScoreRight_split, jointWomanSpouseScoreLeft_split, and_assoc]

end StableMatchingRefutation
