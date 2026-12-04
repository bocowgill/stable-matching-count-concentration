module

public import StableMatchingRefutation.SingleMark.ScoreFacts

/-! # Specifying the two orientations of a labeled stable pair -/

@[expose] public section

open StableMarriage

namespace StableMatchingRefutation

variable {n : ℕ}

/-- Men who receive a worse partner in the first of two matchings. -/
def worsePartnerMen (p : Profile n) (μ ν : Matching n) : Finset (Fin n) :=
  Finset.univ.filter fun m ↦ p.manRank m (ν m) < p.manRank m (μ m)

/-- On tie-free rows, the rank orientation agrees with the spouse-score orientation. -/
theorem mem_worsePartnerMen_iff_score_lt {x : ScoreProfile n}
    (hties : ∀ row, Function.Injective (x row)) (μ ν : Matching n) (m : Fin n) :
    m ∈ worsePartnerMen (profileOfScores x) μ ν ↔
      maleSpouseScore x ν m < maleSpouseScore x μ m := by
  rw [worsePartnerMen, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, profileOfScores, maleSpouseScore,
    rankPermutation_lt_iff (hties (.inl m))]

/-- Read each partner in `μ` as the label of her husband in `ν`. -/
def relativeMenPermutation (μ ν : Matching n) : Matching n := μ.trans ν.symm

/-- Two sets that partition the nontrivial cycles of the relative permutation. -/
structure LabeledPairOrientation (μ ν : Matching n) (U V : Finset (Fin n)) : Prop where
  disjoint : Disjoint U V
  union_support : U ∪ V = (relativeMenPermutation μ ν).support
  preserves_left : ∀ i, relativeMenPermutation μ ν i ∈ U ↔ i ∈ U
  preserves_right : ∀ i, relativeMenPermutation μ ν i ∈ V ↔ i ∈ V

end StableMatchingRefutation
