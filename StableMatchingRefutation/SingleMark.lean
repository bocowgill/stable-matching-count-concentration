module

public import StableMatchingRefutation.SingleMark.Survival
public import StableMatchingRefutation.SingleMark.PittelFirstMoment

/-! # Survival of a single marked stable matching

These results concern the independent uniform preference model and the exact
retained set of the concentration draft. The single-mark theorem has no
mathematical hypotheses. It does not assume concentration of the full count.
-/

@[expose] public section

open Filter MeasureTheory StableMarriage
open scoped Topology

namespace StableMatchingRefutation

/-- A uniform independent matching, conditioned to be stable, passes all three
score cutoffs and the short-cycle cap with probability tending to one. -/
theorem singleMark_survival :
    Tendsto (fun n ↦ (markedStableLaw n).real (markIn (@retained n))) atTop (𝓝 1) :=
  singleMark_survival_of_firstMoment tendsto_expectedNumStableMatchings_div_size_log

/-- Equivalently, the cap retains asymptotically all of the first moment. -/
theorem retained_firstMoment :
    Tendsto (fun n ↦ ∫ x, normalized n x ∂continuousScoreLaw n) atTop (𝓝 1) :=
  singleMark_survival.congr fun n ↦ (retained_mean_eq_marked_probability n).symm

/-- The private nonconcentration conjecture would be false given the remaining
two pair estimates. Neither pair estimate follows just from the single-mark law. -/
theorem refutation_of_comparable_and_twoMark
    (hL : Tendsto (fun n : ℕ ↦ expectedComparablePairs n / ((n : ℝ)*Real.log n)^2)
      atTop (𝓝 (((Real.exp 1)⁻¹)^2)))
    (htwo : Tendsto (fun n ↦ (∑ ab : Matching n × Matching n, (continuousScoreLaw n).real
      {x | ab ∈ incLabels x}) / expectedNumStableMatchings n ^ 2) atTop (𝓝 0)) :
    ¬ Nonconcentration :=
  refutation_of_mark_and_pair_bounds tendsto_expectedNumStableMatchings_div_size_log hL
    singleMark_survival htwo

end StableMatchingRefutation
