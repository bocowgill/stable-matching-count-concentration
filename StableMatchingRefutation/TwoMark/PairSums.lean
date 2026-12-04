module

public import StableMatchingRefutation.TwoMark.PairSumsKernel
public import StableMatchingRefutation.TwoMark.PairPerSizeBounds

/-! # The retained incomparable pair count by orientation size

At fixed labels the score-stability and rank-stability descriptions agree outside
the null set of tied rows. The cap is a test on the market, not part of its law.
-/

@[expose] public section

open Filter MeasureTheory StableMarriage Set
open scoped Topology

namespace StableMatchingRefutation

/-- Both labeled endpoints obey all the manuscript's retention tests. -/
def retainedPairTest {n : ℕ} (x : ScoreProfile n) (μ ν : Matching n) : Prop :=
  μ ∈ retained x ∧ ν ∈ retained x

theorem measurableSet_retainedPairTest {n : ℕ} (μ ν : Matching n) :
    MeasurableSet {x | retainedPairTest x μ ν} :=
  ((measurable_retained n) (measurableSet_mem_finset μ)).inter
    ((measurable_retained n) (measurableSet_mem_finset ν))

/-- The original fixed-label event agrees almost surely with the event used
for the oriented fixed-label envelope and beta integral. -/
theorem incLabels_ae_eq_scorePairEvent {n : ℕ} (μ ν : Matching n) :
    {x | (μ,ν) ∈ incLabels x} =ᵐ[continuousScoreLaw n]
      scoreIncomparablePairEvent retainedPairTest μ ν := by
  classical
  filter_upwards [ae_injective_rows n] with x hx
  apply propext
  change (μ,ν) ∈ incLabels x ↔ IsScoreStable x μ ∧ IsScoreStable x ν ∧
    ¬ Comparable (profileOfScores x) μ ν ∧ retainedPairTest x μ ν
  rw [mem_incLabels]
  have hstable (A : Matching n) (h : A ∈ retained x) : IsScoreStable x A :=
    (isStable_profileOfScores_iff hx A).mp (Finset.mem_filter.mp (retained_subset x h)).2
  constructor
  · rintro ⟨hμ,hν,_,hcomp⟩
    exact ⟨hstable _ hμ, hstable _ hν, hcomp, hμ, hν⟩
  · rintro ⟨_,_,hcomp,hμ,hν⟩
    refine ⟨hμ,hν,?_,hcomp⟩
    rintro rfl
    exact hcomp (Or.inl fun _ ↦ le_rfl)

/-- Exact partition of the actual retained incomparable-pair probability sum. -/
theorem incLabels_sum_eq_sizeMass (n : ℕ) :
    (∑ ab : Matching n × Matching n, (continuousScoreLaw n).real {x | ab ∈ incLabels x}) =
      ∑ s ∈ validPairSizeFinset n, (scorePairSizeMass (@retainedPairTest n) s).toReal := by
  rw [Fintype.sum_prod_type, ← scorePairMass_real_eq_sum_validPairSizeMass
    (measurableSet_retainedPairTest (n := n))]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
    measureReal_congr (incLabels_ae_eq_scorePairEvent μ ν)

/-- For the actual retained count, a uniform vanishing saving on each regular
valid size bin suffices. The exceptional bins require no further estimate. -/
theorem tendsto_incLabels_of_regular_size_saving {e : ℕ → ℝ}
    (he : ∀ᶠ n in atTop, 0 ≤ e n) (he0 : Tendsto e atTop (𝓝 0))
    (hreg : ∀ᶠ n in atTop, ∀ s, ValidPairSizes n s → RegularIncSizes n s →
      (scorePairSizeMass (@retainedPairTest n) s).toReal ≤
        e n * (Real.exp 72 * (1 + Real.log n) * sizeKernel n s.1 s.2)) :
    Tendsto (fun n ↦ (∑ ab : Matching n × Matching n, (continuousScoreLaw n).real
      {x | ab ∈ incLabels x}) / expectedNumStableMatchings n ^ 2) atTop (𝓝 0) := by
  simp_rw [incLabels_sum_eq_sizeMass]
  apply tendsto_sizeMassSum_div_mean_sq validPairSizeFinset
    (fun _ _ hp ↦ mem_validPairSizeFinset.mp hp) _
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Real.exp_pos 72).le he he0
  filter_upwards [hreg] with n hn
  intro p hp
  have hv := mem_validPairSizeFinset.mp hp
  exact ⟨hn p hv, fun _ ↦ scorePairSizeMass_toReal_le_kernel measurableSet_retainedPairTest hv⟩

end StableMatchingRefutation
