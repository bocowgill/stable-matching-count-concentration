module

public import StableMatchingRefutation.TwoMark.CapRemoval
public import StableMatchingRefutation.TwoMark.PaperUpper

/-! # Concentration conditional only on Lennon's sharp comparable-pair upper bound -/

@[expose] public section

open Filter MeasureTheory StableMarriage
open scoped Topology

namespace StableMatchingRefutation

/-- The lower half of the comparable-pair asymptotic is unconditional. It follows
from the retained first moment, not from a comparable-pair integral estimate. -/
theorem comparablePairs_eventually_ge_one_sub (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 - δ ≤ expectedComparablePairs n / expectedNumStableMatchings n ^ 2 := by
  have hl := (((retained_firstMoment.const_mul 2).sub_const 1).sub
    tendsto_inv_expectedNumStableMatchings).sub tendsto_integral_incomparableMass
  have ht : Tendsto (fun n ↦ 2 * (∫ x, normalized n x ∂continuousScoreLaw n) - 1 -
      1 / expectedNumStableMatchings n - (∫ x, incomparableMass n x ∂continuousScoreLaw n))
      atTop (𝓝 1) := by convert hl using 1; norm_num
  filter_upwards [(tendsto_order.mp ht).1 (1 - δ) (by linarith)] with n hn
  exact (hn.le.trans (comparableMass_lower_from_retention n)).trans_eq (integral_comparableMass n)

/-- The sharp upper bound of Lennon (2007), equation (5.2.23), suffices to
refute the private nonconcentration conjecture. Both cap estimates are proved. -/
theorem refutation_of_comparableUpper (h : ComparableUpper) : ¬ Nonconcentration :=
  (refutation_and_l1_of_lennonUpper_and_twoMark h tendsto_incLabels).1

/-- The same single input implies convergence in mean absolute deviation. -/
theorem l1_of_comparableUpper (h : ComparableUpper) :
    Tendsto (fun n ↦ ∫ p, |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|
      ∂(uniformProfile n).toMeasure) atTop (𝓝 0) :=
  (refutation_and_l1_of_lennonUpper_and_twoMark h tendsto_incLabels).2

end StableMatchingRefutation
