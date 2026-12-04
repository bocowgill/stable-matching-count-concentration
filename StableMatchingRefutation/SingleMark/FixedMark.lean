module

public import StableMatchingRefutation.Marking
public import StableMatchingRefutation.SingleMark.Fiber

/-! # The single-mark short-cycle estimate under the stable score law

Score and cycle arguments adapted from the private LennonPittel development at 74c5030b. -/

@[expose] public section
open Function Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped Topology BigOperators ENNReal
namespace StableMatchingRefutation
/-- The exact bad-cycle event occurring in the definition of the retained mark. -/
def cycleOverflow {n : ℕ} (A : Matching n) : Set (ScoreProfile n) :=
  {x | 3/2 * Real.log (cutoff n) < ((shortCycles (profileOfScores x) A (cutoff n)).card : ℝ)}

theorem measurableSet_cycleOverflow {n : ℕ} (A : Matching n) : MeasurableSet (cycleOverflow A) :=
  (measurable_profileOfScores n) (show MeasurableSet {p : Profile n |
    3/2 * Real.log (cutoff n) < ((shortCycles p A (cutoff n)).card : ℝ)} from trivial)

local instance fixedOutcomeSpace (n : ℕ) : MeasurableSpace (Option (Fin n)) := ⊤
local instance fixedOutcomeDiscrete (n : ℕ) : DiscreteMeasurableSpace (Option (Fin n)) := ⟨fun _ ↦ trivial⟩

/-- For each fixed matching, integrate the conditional graph bound on the good
diagonals. The right-hand side includes the probability of stability itself. -/
theorem eventually_stable_cycleOverflow_le :
    ∀ᶠ n : ℕ in atTop, ∀ A : Matching n,
      continuousScoreLaw n {x | IsScoreStable x A ∧ GoodSpouseScores x A ∧ x ∈ cycleOverflow A} ≤
        ENNReal.ofReal (20 / Real.log (cutoff n)) * continuousScoreLaw n {x | IsScoreStable x A} := by
  filter_upwards [eventually_coexposureSuccessorPerturbation_bounds,eventually_singleMark_power,
    tendsto_cutoff_atTop.eventually_ge_atTop 2] with n hn hp hL
  intro A
  let E := cycleOverflow A
  let C := goodDiagonalScores n
  let b := ENNReal.ofReal (20 / Real.log (cutoff n))
  have hE : MeasurableSet E := measurableSet_cycleOverflow A
  let F := E.indicator (1 : ScoreProfile n → ℝ≥0∞)
  have hf : Measurable F := measurable_const.indicator hE
  have he : {x | IsScoreStable x A ∧ GoodSpouseScores x A ∧ x ∈ E} =
      E ∩ {x | IsScoreStable x A ∧ (splitScorePairs A x).1 ∈ C} := by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff,C,mem_goodDiagonalScores_iff]
    tauto
  have hstable := continuousScoreLaw_lintegral_stable_and_diagonal_rows A
    (C := univ) MeasurableSet.univ (f := fun _ ↦ 1) measurable_const
  simp only [mem_univ,and_true,Measure.restrict_univ,lintegral_one,
    Measure.restrict_apply_univ,Measure.pi_univ] at hstable
  rw [he, ← Measure.restrict_apply hE, ← lintegral_indicator_one hE]
  change (∫⁻ x in _, F x ∂continuousScoreLaw n) ≤ _
  rw [continuousScoreLaw_lintegral_stable_and_diagonal_rows A (measurableSet_goodDiagonalScores n) hf,
    hstable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono_ae' (measurableSet_goodDiagonalScores n) ?_).trans
    (setLIntegral_le_lintegral _ _)
  filter_upwards [ae_diagonalMale_mem_Ico n, ae_diagonalPairAt_mem_Icc n,
    ae_diagonal_ae_normalizedStableRows A] with d hx hy' ht hd
  have hy (i) := (hy' i).2
  let ν := normalizedStableScoreRowLaw d
  let v := forwardSuccessorOutcomeLaw d
  have (i : Fin n) : IsProbabilityMeasure (v i) := forwardSuccessorOutcomeLaw_isProbabilityMeasure d i (hx i) hy
  let D := {f : Fin n → Option (Fin n) | 3/2 * Real.log (cutoff n) <
    (commonForwardCycleCount Finset.univ (cutoff n) f : ℝ)}
  let g := fun (r : OffDiagonalScoreRows n) i ↦ forwardSuccessorOutcome d i (r i)
  have hD : MeasurableSet D := .of_discrete
  have hg : Measurable g := Measurable.of_eval fun i ↦ (measurable_forwardSuccessorOutcome d i).comp (measurable_pi_apply i)
  have hpush : (Measure.pi ν) (g ⁻¹' D) = (Measure.pi v) D := by
    rw [← Measure.map_apply hg hD, map_forwardSuccessorOutcome_pi d hx hy]
  have hint : (∫⁻ r, F ((splitScorePairs A).symm (d,(offDiagonalRowsEquiv n).symm r)) ∂Measure.pi ν) =
      (Measure.pi v) D := by
    rw [← hpush, ← lintegral_indicator_one (hg hD)]
    apply lintegral_congr_ae
    filter_upwards [ht hx hy] with r hr
    have heq := shortCycles_card_reconstructed A d r (cutoff n) hr.2 hr.1
    have hi : ((splitScorePairs A).symm (d,(offDiagonalRowsEquiv n).symm r) ∈ E) ↔ r ∈ g ⁻¹' D := by
      change (3/2 * Real.log (cutoff n) < _) ↔ (3/2 * Real.log (cutoff n) < _)
      rw [heq]
    by_cases hr' : r ∈ g ⁻¹' D
    · rw [indicator_of_mem hr']; exact indicator_of_mem (hi.mpr hr') _
    · rw [indicator_of_notMem hr']; exact indicator_of_notMem (mt hi.mp hr') _
  let p := fun i ↦ diagonalFemale d i / diagonalFemaleTotal d
  have nonneg (i) : 0 ≤ p i := div_nonneg (hy i).1 (by linarith [hd.1])
  have sum_one : ∑ i, p i = 1 := by
    rw [show ∑ i, p i = diagonalFemaleTotal d / diagonalFemaleTotal d by
      simp only [p,diagonalFemaleTotal,Finset.sum_div]]
    apply div_self
    linarith [hd.1]
  have hub : (Measure.pi v) D ≤ b := singleMark_cycleTail_le v p nonneg sum_one
    (by linarith [hn.2.1] : 1 ≤ 1+coexposureSuccessorPerturbation n)
    (normalized_arc_upper d hd hx hy hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2 hn.2.1) hL hp
  rw [pi_stableScoreRowLaw_eq_smul_normalized d hx hy, lintegral_smul_measure]
  change _ * (∫⁻ r, _ ∂Measure.pi ν) ≤ b * _
  rw [hint, ← prod_stableScoreRowLaw_univ, mul_comm b]
  exact mul_le_mul_right hub _

end StableMatchingRefutation
