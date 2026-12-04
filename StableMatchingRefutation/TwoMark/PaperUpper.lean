module

public import StableMatchingRefutation.TwoMark.OneSided

/-! # Express the one-sided comparable-pair estimate on Lennon's scale -/

@[expose] public section

open Filter MeasureTheory StableMarriage
open scoped Topology

namespace StableMatchingRefutation

/-- The sharp upper coefficient in the literature, with no lower-bound hypothesis.
The expectation counts both directions of each strict comparable pair. -/
def ComparableUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    expectedComparablePairs n / ((n : ℝ) * Real.log n)^2 ≤ ((Real.exp 1)⁻¹)^2 + ε

theorem comparableUpper_normalized (hu : ComparableUpper) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      expectedComparablePairs n / expectedNumStableMatchings n ^ 2 ≤ 1 + δ := by
  intro δ hδ
  let c := ((Real.exp 1)⁻¹)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hδc : 0 < δ*c/2 := by positivity
  have hp := (tendsto_expectedNumStableMatchings_div_size_log.pow 2).const_mul (1 + δ)
  have ht := (tendsto_order.mp hp).1 (c + δ*c/2) (show _ < (1+δ)*c by nlinarith)
  filter_upwards [hu _ hδc, ht, eventually_gt_atTop (1 : ℕ)] with n hs hb hn
  have hscale : 0 < (n : ℝ) * Real.log n := mul_pos (by positivity)
    (Real.log_pos (by exact_mod_cast hn))
  have hbound : expectedComparablePairs n / ((n : ℝ)*Real.log n)^2 ≤
      (1+δ) * (expectedNumStableMatchings n / ((n : ℝ)*Real.log n))^2 :=
    hs.trans hb.le
  rw [div_pow, ← mul_div_assoc] at hbound
  exact (div_le_iff₀ (sq_pos_of_pos (mean_pos n))).2
    ((div_le_div_iff_of_pos_right (sq_pos_of_pos hscale)).1 hbound)

/-- Lennon's sharp upper estimate and the two-mark cap suffice, without any
asymptotic lower bound for comparable pairs. -/
theorem refutation_and_l1_of_lennonUpper_and_twoMark (hu : ComparableUpper)
    (htwo : Tendsto (fun n ↦ (∑ ab : Matching n × Matching n, (continuousScoreLaw n).real
      {x | ab ∈ incLabels x}) / expectedNumStableMatchings n ^ 2) atTop (𝓝 0)) :
    ¬ Nonconcentration ∧
      Tendsto (fun n ↦ ∫ p, |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|
        ∂(uniformProfile n).toMeasure) atTop (𝓝 0) :=
  refutation_and_l1_of_upper_and_twoMark (comparableUpper_normalized hu) htwo

end StableMatchingRefutation
