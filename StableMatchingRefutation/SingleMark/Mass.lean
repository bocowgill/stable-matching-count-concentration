module

public import StableMatchingRefutation.Marking
public import StableMatchingRefutation.SingleMark.Radial

/-! # Absolute fixed-label mass estimates for score irregularity

Score and cycle arguments adapted from the private LennonPittel development at 74c5030b. -/

@[expose] public section
open Function Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped Topology BigOperators ENNReal
namespace StableMatchingRefutation
/-- Total expected number of matching labels satisfying a fixed-label score event. -/
noncomputable def labelMass {n : ℕ} (E : Matching n → Set (ScoreProfile n)) : ℝ :=
  ∑ A, (continuousScoreLaw n).real (E A)

theorem labelMass_eq_toReal {n : ℕ} (E : Matching n → Set (ScoreProfile n)) :
    labelMass E = (∑ A, continuousScoreLaw n (E A)).toReal :=
  (ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)).symm

theorem labelMass_stable (n : ℕ) : labelMass (fun A : Matching n ↦ {x | IsScoreStable x A}) =
    expectedNumStableMatchings n := by
  let h := measurePreserving_profileOfScores n
  have hm : Measurable (stableMarks n) :=
    (measurable_of_countable (@stableSet n)).comp (measurable_profileOfScores n)
  calc
    _ = ∑ A : Matching n, (continuousScoreLaw n).real {x | A ∈ stableMarks n x} := by
      apply Finset.sum_congr rfl
      intro A _
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [ae_injective_rows n] with x hx
      apply propext
      simpa [stableMarks,stableSet] using (isStable_profileOfScores_iff hx A).symm
    _ = _ := (integral_card_eq_sum_events _ _ hm).symm
    _ = _ := by
      simp only [stableMarks,card_stableSet]
      let f := fun p : Profile n ↦ (numStableMatchings p : ℝ)
      have he := integral_map (μ := continuousScoreLaw n) h.measurable.aemeasurable (f := f) (measurable_of_countable f).aestronglyMeasurable
      rw [h.map_eq] at he
      exact he.symm

def lowRadius {n : ℕ} (A : Matching n) : Set (ScoreProfile n) :=
  {x | IsScoreStable x A ∧ spouseVectorTotal (femaleSpouseByHusband A x) ≤ (Real.log n)^4}

def largeShare {n : ℕ} (A : Matching n) : Set (ScoreProfile n) :=
  {x | IsScoreStable x A ∧ femaleSpouseByHusband A x ∈ largeRelativeSpouseScoreSet n}

theorem tinyMass_ne_top (n : ℕ) : pittelTinyMass n ≠ ⊤ := by
  unfold pittelTinyMass
  rw [← sum_measure_scoreStable_and_femaleSpouse_eq_pittelDensity (measurableSet_smallSpouseScoreSet n)]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _

theorem lowRadius_mass_le {n : ℕ} (hn : 0 < n) (ht : 2 ≤ (Real.log n)^4) :
    labelMass (@lowRadius n) ≤ (pittelTinyMass n).toReal +
      Real.exp 3 * ((n : ℝ) * Real.log ((Real.log n)^4 / 2) + 2) := by
  have hB : MeasurableSet {y : Fin n → ℝ | spouseVectorTotal y ≤ (Real.log n)^4} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  have hp := pittelSmallMass_le hn ht
  rw [labelMass_eq_toReal]
  have he := sum_measure_scoreStable_and_femaleSpouse_eq_pittelDensity hB
  change (∑ A : Matching n, continuousScoreLaw n (lowRadius A)) = _ at he
  rw [he]
  have hp₀ : 0 ≤ Real.exp 3 * ((n : ℝ)*Real.log ((Real.log n)^4/2)+2) :=
    mul_nonneg (Real.exp_pos _).le (by have := Real.log_nonneg (show 1 ≤ (Real.log n)^4/2 by linarith); positivity)
  apply ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hp₀)
  rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg hp₀, ENNReal.ofReal_toReal (tinyMass_ne_top n)]

theorem tendsto_largeShare_zero : Tendsto (fun n ↦ labelMass (@largeShare n)) atTop (𝓝 0) := by
  have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp
    tendsto_sum_stable_largeRelativeSpouseScore_zero
  simpa only [labelMass_eq_toReal, largeShare, Function.comp_def,ENNReal.toReal_zero] using h

end StableMatchingRefutation
