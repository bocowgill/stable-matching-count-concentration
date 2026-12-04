module

public import StableMatchingRefutation.Pairs

/-! # Fixed-gap probabilities under the original uniform profile law -/

@[expose] public section
open Filter MeasureTheory StableMarriage
open scoped Topology
namespace StableMatchingRefutation

theorem fixed_gap_of_l1
    (hl : Tendsto (fun n ↦ ∫ p, |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|
        ∂(uniformProfile n).toMeasure) atTop (𝓝 0)) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n ↦ (uniformProfile n).toMeasure.real
      {p | a ≤ |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|}) atTop (𝓝 0) := by
  have hupper := hl.div_const a
  rw [zero_div] at hupper
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hupper
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm]
  apply mul_meas_ge_le_integral_of_nonneg
  · exact ae_of_all _ fun _ ↦ abs_nonneg _
  · exact Integrable.of_finite

theorem lower_tail_of_l1
    (hl : Tendsto (fun n ↦ ∫ p, |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|
        ∂(uniformProfile n).toMeasure) atTop (𝓝 0)) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n ↦ (uniformProfile n).toMeasure.real
      {p | (numStableMatchings p : ℝ) ≤ (1-a) * expectedNumStableMatchings n}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) (fixed_gap_of_l1 hl a ha)
  intro p hp
  have h := (div_le_iff₀ (mean_pos n)).2 hp
  exact le_trans (by linarith : a ≤ -((numStableMatchings p : ℝ)/expectedNumStableMatchings n-1)) (neg_le_abs _)

end StableMatchingRefutation
