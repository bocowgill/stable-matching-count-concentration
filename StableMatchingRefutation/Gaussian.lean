module

public import StableMatchingRefutation.Full
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # No nondegenerate Gaussian limit at the unscaled logarithmic normalization

The fixed-gap estimate makes the probability of the open logarithmic tail
`(1, ∞)` tend to zero. Portmanteau would then force a putative weak limit to
give zero mass to this interval, contrary to every positive-variance Gaussian.
This argument does not concern rescaled fluctuations. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory StableMarriage
open scoped Topology NNReal ENNReal
namespace StableMatchingRefutation

/-- Negation of the private fixed-variance lognormality conjecture. -/
theorem not_stableMatchingCount_lognormality :
    ¬ ∃ (m : ℝ) (v : ℝ≥0), 0 < v ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : Profile n) ↦ Real.log ((numStableMatchings ω : ℝ) /
          expectedNumStableMatchings n))
        atTop id (fun n ↦ (uniformProfile n).toMeasure) (gaussianReal m v) := by
  rintro ⟨m, v, hv, h⟩
  let P (n : ℕ) := (uniformProfile n).toMeasure
  let X (n : ℕ) (p : Profile n) : ℝ := (numStableMatchings p : ℝ) / expectedNumStableMatchings n
  let Y (n : ℕ) (p : Profile n) : ℝ := Real.log (X n p)
  have hgap : Tendsto (fun n ↦ P n {p | 1 ≤ |X n p - 1|}) atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_ofReal.tendsto 0).comp
      (stableMatchingCount_fixedGap 1 zero_lt_one)
    rw [ENNReal.ofReal_zero] at ht
    apply ht.congr
    intro n
    exact ofReal_measureReal (measure_ne_top _ _)
  have htail : Tendsto (fun n ↦ ((P n).map (Y n)) (Set.Ioi 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Ioi]
    apply measure_mono
    intro p hp
    change 1 < Real.log (X n p) at hp
    change 1 ≤ |X n p - 1|
    have hx : 0 ≤ X n p := div_nonneg (Nat.cast_nonneg _) (mean_pos n).le
    have hpos : 0 < X n p := lt_of_le_of_ne hx fun he ↦ by norm_num [← he] at hp
    exact hp.le.trans ((Real.log_le_sub_one_of_pos hpos).trans (le_abs_self _))
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto
    (isOpen_Ioi (a := (1 : ℝ)))
  change ((gaussianReal m v).map id) (Set.Ioi 1) ≤
    atTop.liminf (fun n ↦ ((P n).map (Y n)) (Set.Ioi 1)) at hport
  rw [Measure.map_id, htail.liminf_eq] at hport
  have hzero := gaussianReal_absolutelyContinuous' m hv.ne' (le_zero_iff.mp hport)
  simp at hzero

end StableMatchingRefutation
