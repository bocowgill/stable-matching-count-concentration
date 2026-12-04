module
public import StableMatchingRefutation.Gaussian

/-! # Proved statements for the stable-matching concentration submission -/

public section

open Filter MeasureTheory StableMarriage
open scoped NNReal Topology

namespace StableMatchingCount

/-- The normalized stable-matching count converges to one in mean absolute deviation. -/
theorem concentration :
    Tendsto (fun n ↦ ∫ p, |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|
      ∂(uniformProfile n).toMeasure) atTop (𝓝 0)  :=
  StableMatchingRefutation.stableMatchingCount_l1

/-- Without further rescaling, the log ratio has no Gaussian limit of positive variance. -/
theorem no_fixed_lognormal_limit :
    ¬ ∃ (m : ℝ) (v : ℝ≥0), 0 < v ∧
      TendstoInDistribution
        (fun (n : ℕ) (p : Profile n) ↦ Real.log ((numStableMatchings p : ℝ) /
          expectedNumStableMatchings n))
        atTop id (fun n ↦ (uniformProfile n).toMeasure) (ProbabilityTheory.gaussianReal m v) :=
  StableMatchingRefutation.not_stableMatchingCount_lognormality

end StableMatchingCount
