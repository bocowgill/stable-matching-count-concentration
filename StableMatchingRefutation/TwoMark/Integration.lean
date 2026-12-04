module

public import StableMatchingRefutation.TwoMark.ScoreProduct

/-! # Integrating a cap without conditioning the marked spouse scores on the cap -/

@[expose] public section

open MeasureTheory Set StableMarriage
open scoped ENNReal

namespace StableMatchingRefutation

variable {n : ℕ} (μ ν : Matching n)

/-- The jointly stable profiles whose marked scores belong to the specified sector. -/
def twoMarkStableSector (C : Set (JointSpouseScores μ ν)) : Set (ScoreProfile n) :=
  {x | IsScoreStable x μ ∧ IsScoreStable x ν ∧ (splitTwoMatchingScores μ ν x).1 ∈ C}

/-- A cap can depend on every score, including the scores not fixed in the fiber. -/
def twoMarkEventFiber (E : Set (ScoreProfile n)) (d : JointSpouseScores μ ν) :
    Set (JointOffSpouseScores μ ν) :=
  (fun v ↦ (splitTwoMatchingScores μ ν).symm (d, v)) ⁻¹' E

/-- Exact cap probability integrated against the unrestricted stable-sector density.
The identity holds also for zero stability mass, without a normalization hypothesis. -/
theorem measure_twoMarkStableSector_inter_event
    {C : Set (JointSpouseScores μ ν)} (hC : MeasurableSet C)
    {E : Set (ScoreProfile n)} (hE : MeasurableSet E) :
    continuousScoreLaw n (E ∩ twoMarkStableSector μ ν C) =
      ∫⁻ d in C ∩ jointMarkedNonblocking μ ν,
        jointOffSpouseScoreLaw μ ν (jointOffSpouseNonblocking d) *
          jointOffSpouseProbabilityLaw d (twoMarkEventFiber μ ν E d) ∂jointSpouseScoreLaw μ ν := by
  classical
  rw [← Measure.restrict_apply hE, ← lintegral_indicator_one hE]
  rw [twoMarkStableSector, continuousScoreLaw_lintegral_twoStable μ ν hC (f := E.indicator 1)
    (measurable_const.indicator hE)]
  refine lintegral_congr fun d ↦ ?_
  let g := fun v : JointOffSpouseScores μ ν ↦ (splitTwoMatchingScores μ ν).symm (d, v)
  have hg : Measurable g := (splitTwoMatchingScores μ ν).symm.measurable.comp
    (measurable_const.prodMk measurable_id)
  have hf : (fun v ↦ E.indicator (1 : ScoreProfile n → ℝ≥0∞) (g v)) =
      (twoMarkEventFiber μ ν E d).indicator (1 : JointOffSpouseScores μ ν → ℝ≥0∞) := by
    ext v
    by_cases hv : g v ∈ E <;> simp [twoMarkEventFiber, Set.indicator, g] at *
  change (∫⁻ v, E.indicator _ (g v) ∂Measure.pi (jointOffSpouseCellLaw d)) = _
  have hm : MeasurableSet (twoMarkEventFiber μ ν E d) := hE.preimage hg
  rw [hf, lintegral_indicator_one hm, ← jointOffSpouseScoreLaw_restrict_nonblocking]
  by_cases hd : jointOffSpouseScoreLaw μ ν (jointOffSpouseNonblocking d) = 0
  · simp [Measure.restrict_eq_zero.mpr hd, hd]
  · rw [jointOffSpouseScoreLaw_restrict_eq_smul_probabilityLaw d hd, Measure.smul_apply,
      smul_eq_mul]

/-- Integrate a uniform bound on the normalized cap probability. The right-hand side
retains the full, uncapped joint-stability probability on the same marked sector. -/
theorem measure_twoMarkStableSector_inter_event_le
    {C : Set (JointSpouseScores μ ν)} (hC : MeasurableSet C)
    {E : Set (ScoreProfile n)} (hE : MeasurableSet E) {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hcap : ∀ᵐ d ∂jointSpouseScoreLaw μ ν, d ∈ C → d ∈ jointMarkedNonblocking μ ν →
      jointOffSpouseScoreLaw μ ν (jointOffSpouseNonblocking d) ≠ 0 →
      jointOffSpouseProbabilityLaw d (twoMarkEventFiber μ ν E d) ≤ b) :
    continuousScoreLaw n (E ∩ twoMarkStableSector μ ν C) ≤
      b * continuousScoreLaw n (twoMarkStableSector μ ν C) := by
  have hs := continuousScoreLaw_lintegral_twoStable μ ν hC (f := fun _ ↦ 1) measurable_const
  simp only [lintegral_one, Measure.restrict_apply_univ, ← jointOffSpouseScoreLaw_restrict_nonblocking]
    at hs
  rw [measure_twoMarkStableSector_inter_event μ ν hC hE, twoMarkStableSector, hs,
    ← lintegral_const_mul' _ _ hb]
  apply setLIntegral_mono_ae' (hC.inter (measurableSet_jointMarkedNonblocking μ ν))
  filter_upwards [hcap] with d hd hmem
  by_cases hmass : jointOffSpouseScoreLaw μ ν (jointOffSpouseNonblocking d) = 0
  · simp [hmass]
  · rw [mul_comm b]
    exact mul_le_mul_right (hd hmem.1 hmem.2 hmass) _

end StableMatchingRefutation
