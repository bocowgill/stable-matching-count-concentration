module

public import StableMatchingRefutation.ComparableSectorIntegral
public import StableMatchingRefutation.ComparableFinish
public import StableMatchingRefutation.FixedGap

/-! # Concentration of the number of stable matchings in a uniform random market

Here each participant's complete strict preference list is an independent uniform
permutation. The normalization is the mean of the full count under the same law.
No single-mark, two-mark, or literature asymptotic is assumed. -/

@[expose] public section
open Filter MeasureTheory StableMarriage
open scoped Topology
namespace StableMatchingRefutation

/-- The expected number of ordered, distinct comparable pairs has upper coefficient
exp(-2) on the (n log n)² scale (Lennon 2007, equation (5.2.23)). -/
theorem comparableUpper : ComparableUpper :=
  comparableUpper_of_central_beta (Real.exp 48) (Real.exp_pos _).le
    eventually_betterBaseProb_le_centralBeta

/-- Both halves of the comparable-pair asymptotic on the original literature
scale. The lower half follows from retention and nonnegativity of the centered square. -/
theorem comparablePairs_asymptotic :
    Tendsto (fun n : ℕ ↦ expectedComparablePairs n / ((n : ℝ)*Real.log n)^2)
      atTop (𝓝 (((Real.exp 1)⁻¹)^2)) := by
  have h := comparableMass_tendsto_of_upper_and_twoMark (comparableUpper_normalized comparableUpper)
    tendsto_integral_incomparableMass
  simp_rw [integral_comparableMass] at h
  have h' := h.mul (tendsto_expectedNumStableMatchings_div_size_log.pow 2)
  rw [one_mul] at h'
  apply h'.congr
  intro n
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero 2 (mean_pos n).ne')]

/-- The normalized full stable-matching count converges to one in L¹. -/
theorem stableMatchingCount_l1 :
    Tendsto (fun n ↦ ∫ p, |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|
      ∂(uniformProfile n).toMeasure) atTop (𝓝 0) :=
  l1_of_comparableUpper comparableUpper

/-- Every fixed positive relative deviation has probability tending to zero. -/
theorem stableMatchingCount_fixedGap (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n ↦ (uniformProfile n).toMeasure.real
      {p | a ≤ |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|}) atTop (𝓝 0) :=
  fixed_gap_of_l1 stableMatchingCount_l1 a ha

/-- In particular, the lower tail specified by the private conjecture vanishes. -/
theorem stableMatchingCount_lowerTail (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n ↦ (uniformProfile n).toMeasure.real
      {p | (numStableMatchings p : ℝ) ≤ (1-a)*expectedNumStableMatchings n}) atTop (𝓝 0) :=
  lower_tail_of_l1 stableMatchingCount_l1 a ha

/-- Unconditional negation of the private Stable Matching Count Nonconcentration
Conjecture, whose type is independently compared with this proposition in Audit. -/
theorem refutation : ¬ Nonconcentration :=
  refutation_of_comparableUpper comparableUpper

end StableMatchingRefutation
