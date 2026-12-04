module

public import StableMatchingRefutation

/-! # Interpreting the retained first moment as a conditional probability for a random mark -/

@[expose] public section

open Filter MeasureTheory Set StableMarriage
open scoped Topology

namespace StableMatchingRefutation

noncomputable section

section Mark
variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Draw the matching label independently, before observing the scores. -/
def markTrial := ((PMF.fintypeUniform ι).toMeasure).prod ν

instance : IsProbabilityMeasure (markTrial (ι := ι) ν) := by unfold markTrial; infer_instance

def markIn (s : Ω → Finset ι) : Set (ι × Ω) := {w | w.1 ∈ s w.2}

omit [Nonempty ι] in
private theorem markIn_measurable {s : Ω → Finset ι} (hs : Measurable s) :
    MeasurableSet (markIn s) :=
  (measurable_from_prod_countable_right fun i ↦ (measurable_finset_mem i).comp hs).setOf

/-- Before conditioning, a uniformly drawn mark hits the random set with probability
equal to the set's mean cardinality divided by the number of possible labels. -/
theorem markIn_probability (s : Ω → Finset ι) (hs : Measurable s) :
    (markTrial (ι := ι) ν).real (markIn s) = (∫ x, ((s x).card : ℝ) ∂ν) / Fintype.card ι := by
  let E := markIn s
  have he : MeasurableSet E := markIn_measurable hs
  have ht : Integrable (E.indicator (1 : ι × Ω → ℝ)) (markTrial ν) :=
    (integrable_const (1 : ℝ)).indicator he
  rw [← integral_indicator_one he, markTrial, integral_prod _ ht, PMF.integral_eq_sum,
    integral_card_eq_sum_events _ _ hs]
  have hi (i : ι) : ∫ x, E.indicator (1 : ι × Ω → ℝ) (i,x) ∂ν =
      ν.real {x | i ∈ s x} := by
    rw [← integral_indicator_one (μ := ν) (s := {x | i ∈ s x}) (hs (measurableSet_mem_finset i))]
    apply integral_congr_ae (ae_of_all _ _)
    intro x
    by_cases h : i ∈ s x <;> simp [E, markIn, Set.indicator, h]
  simp_rw [hi, PMF.fintypeUniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- After conditioning on stability, the retained fraction is a ratio of *means*, not
the ordinary expectation of the within-market fraction. -/
theorem conditional_markIn (r s : Ω → Finset ι) (hr : Measurable r) (hs : Measurable s)
    (hsub : ∀ x, r x ⊆ s x) :
    (ProbabilityTheory.cond (markTrial ν) (markIn s)).real (markIn r) =
      (∫ x, ((r x).card : ℝ) ∂ν) / (∫ x, ((s x).card : ℝ) ∂ν) := by
  have he : markIn r ⊆ markIn s := fun x hx ↦ hsub x.2 hx
  rw [Measure.real, ProbabilityTheory.cond_apply (markIn_measurable hs), inter_eq_right.mpr he,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((markTrial ν).real (markIn s))⁻¹ * (markTrial ν).real (markIn r) = _
  rw [markIn_probability _ _ hr, markIn_probability _ _ hs]
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [div_eq_mul_inv, hc, mul_comm, mul_left_comm, mul_assoc]

end Mark

local instance matchingSpace (n : ℕ) : MeasurableSpace (Matching n) := ⊤
local instance matchingDiscrete (n : ℕ) : DiscreteMeasurableSpace (Matching n) := ⟨fun _ ↦ trivial⟩

def stableMarks (n : ℕ) (x : ScoreProfile n) := stableSet (profileOfScores x)
def markedStableLaw (n : ℕ) : Measure (Matching n × ScoreProfile n) :=
  ProbabilityTheory.cond (markTrial (continuousScoreLaw n)) (markIn (stableMarks n))

/-- Exact first-moment bridge for the paper's cap at every n. -/
theorem retained_mean_eq_marked_probability (n : ℕ) :
    (∫ x, normalized n x ∂continuousScoreLaw n) =
      (markedStableLaw n).real (markIn (@retained n)) := by
  have hstable : Measurable (stableMarks n) :=
    (measurable_of_countable (@stableSet n)).comp (measurable_profileOfScores n)
  unfold markedStableLaw
  rw [conditional_markIn _ _ _ (measurable_retained n) hstable retained_subset]
  have hm := measurePreserving_profileOfScores n
  let f : Profile n → ℝ := fun p ↦ numStableMatchings p
  have h := integral_map (μ := continuousScoreLaw n) hm.measurable.aemeasurable (f := f)
    (measurable_of_countable f).aestronglyMeasurable
  rw [hm.map_eq] at h
  unfold normalized stableMarks
  simp only [card_stableSet, integral_div]
  rw [← h]
  rfl

/-- The one-mark and two-mark probabilistic obligations, in exactly the form needed for
the draft's refutation. The two-mark sum is under the ordinary market law. -/
theorem refutation_of_mark_and_pair_bounds
    (hP : Tendsto (fun n : ℕ ↦ expectedNumStableMatchings n / ((n : ℝ)*Real.log n))
      atTop (𝓝 ((Real.exp 1)⁻¹)))
    (hL : Tendsto (fun n : ℕ ↦ expectedComparablePairs n / ((n : ℝ)*Real.log n)^2)
      atTop (𝓝 (((Real.exp 1)⁻¹)^2)))
    (hone : Tendsto (fun n ↦ (markedStableLaw n).real (markIn (@retained n))) atTop (𝓝 1))
    (htwo : Tendsto (fun n ↦ (∑ ab : Matching n × Matching n, (continuousScoreLaw n).real
      {x | ab ∈ incLabels x}) / expectedNumStableMatchings n ^ 2) atTop (𝓝 0)) :
    ¬ Nonconcentration :=
  refutation_of_paper_inputs hP hL (hone.congr fun n ↦ (retained_mean_eq_marked_probability n).symm) htwo

end
end StableMatchingRefutation
