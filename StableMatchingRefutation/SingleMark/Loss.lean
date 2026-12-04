module

public import StableMatchingRefutation.Marking
public import StableMatchingRefutation.SingleMark.FixedMark
public import StableMatchingRefutation.SingleMark.Mass

/-! # Decomposing the actual first-moment loss into its three score tests and cycle overflow

Score and cycle arguments adapted from the private LennonPittel development at 74c5030b. -/

@[expose] public section
open Function Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped Topology BigOperators ENNReal
namespace StableMatchingRefutation
private theorem real_bound {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {E F : Set α} {b : ℝ} (hb : 0 ≤ b) (h : ν E ≤ ENNReal.ofReal b * ν F) :
    ν.real E ≤ b * ν.real F := by
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h

private theorem stable_covered {n : ℕ} (A : Matching n) (ht : 2 ≤ (Real.log n)^4)
    (hl : 0 ≤ Real.log n) :
    {x | IsScoreStable x A} ≤ᶠ[ae (continuousScoreLaw n)]
      ((((({x | A ∈ retained x} ∪ lowRadius A) ∪ largeShare A) ∪ badMaleSpouseScores A) ∪
        {x | IsScoreStable x A ∧ GoodSpouseScores x A ∧ x ∈ cycleOverflow A}) : Set (ScoreProfile n)) := by
  filter_upwards [ae_unitOpen_scores n,ae_injective_rows n] with x hx hx' hs
  change IsScoreStable x A at hs
  let Y := femaleSpouseTotal x A
  have he : Y = spouseVectorTotal (femaleSpouseByHusband A x) := femaleSpouseTotal_eq_sum_byHusband A x
  by_cases hr : (Real.log n)^4 ≤ Y
  · have hY : 2 ≤ Y := ht.trans hr
    by_cases hp : ∀ j, femaleSpouseScore x A j / Y ≤ 12 * Real.log n / n
    · by_cases hm : ∀ i, maleSpouseScore x A i ≤ 8 * Real.log n / (Y-1)
      · have hg : GoodSpouseScores x A := ⟨hY,hp,hm⟩
        by_cases hc : x ∈ cycleOverflow A
        · exact Or.inr ⟨hs,hg,hc⟩
        · apply Or.inl (Or.inl (Or.inl (Or.inl ?_)))
          classical
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(isStable_profileOfScores_iff hx' A).mpr hs⟩,
            ⟨hr,?_,hp⟩,le_of_not_gt hc⟩
          intro i
          refine (hm i).trans ?_
          change 8*Real.log n/(Y-1) ≤ 16*Real.log n/Y
          rw [div_le_div_iff₀ (by linarith : 0 < Y-1) (by linarith : 0 < Y)]
          nlinarith [mul_nonneg hl (sub_nonneg.mpr hY)]
      · obtain ⟨i,hi⟩ := not_forall.mp hm
        exact Or.inl (Or.inr ⟨hs,hY,i,lt_of_not_ge hi⟩)
    · obtain ⟨j,hj⟩ := not_forall.mp hp
      have hy (i) : femaleSpouseByHusband A x i ∈ Ioo (0:ℝ) 1 := hx (.inr (A i)) _
      apply Or.inl (Or.inl (Or.inr ?_))
      refine ⟨hs,fun i ↦ (hy i).1.le,he ▸ hY,?_,A.symm j,?_⟩
      · exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hy i).2.le)).trans_eq (by simp)
      · rw [← he]
        simpa [femaleSpouseByHusband] using lt_of_not_ge hj
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hs,he ▸ (lt_of_not_ge hr).le⟩)))

/-- All losses relative to the first moment, without double-counting assumptions. -/
theorem eventually_mean_le_retained_add_losses :
    ∀ᶠ n : ℕ in atTop, expectedNumStableMatchings n ≤
      labelMass (fun A : Matching n ↦ {x | A ∈ retained x}) +
      labelMass (@lowRadius n) + labelMass (@largeShare n) +
      (8/(n:ℝ)^7 + 20/Real.log (cutoff n)) * expectedNumStableMatchings n := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop 2,eventually_stable_cycleOverflow_le,
    eventually_ge_atTop (1:ℕ),tendsto_cutoff_atTop.eventually_ge_atTop 2] with n ht hcy hn hcut
  change 2 ≤ Real.log (n : ℝ) at ht
  have hr : 2 ≤ (Real.log n)^4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ht 4]
  have hlogL : 0 ≤ Real.log (cutoff n) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ cutoff n by omega))
  let ν := continuousScoreLaw n
  let S (A : Matching n) := {x | IsScoreStable x A}
  let R (A : Matching n) : Set (ScoreProfile n) := {x | A ∈ retained x}
  have hlocal (A : Matching n) : ν.real (S A) ≤ ν.real (R A) +
      ν.real (lowRadius A) + ν.real (largeShare A) +
      (8/(n:ℝ)^7 + 20/Real.log (cutoff n)) * ν.real (S A) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (stable_covered A hr (by linarith)))
    let B := badMaleSpouseScores A
    let C := {x | IsScoreStable x A ∧ GoodSpouseScores x A ∧ x ∈ cycleOverflow A}
    change ν.real (S A) ≤ ν.real (((R A ∪ lowRadius A) ∪ largeShare A) ∪ B ∪ C) at h
    have h1 := measureReal_union_le (μ := ν) (R A) (lowRadius A)
    have h2 := measureReal_union_le (μ := ν) (R A ∪ lowRadius A) (largeShare A)
    have h3 := measureReal_union_le (μ := ν) ((R A ∪ lowRadius A) ∪ largeShare A) B
    have h4 := measureReal_union_le (μ := ν) (((R A ∪ lowRadius A) ∪ largeShare A) ∪ B) C
    have hb : ν.real B ≤ 8/(n:ℝ)^7 * ν.real (S A) := real_bound ν (by positivity) (measure_badMaleSpouseScores_le hn A)
    have hc : ν.real C ≤ 20/Real.log (cutoff n) * ν.real (S A) := real_bound ν (by positivity) (hcy A)
    linarith only [h,h1,h2,h3,h4,hb,hc,add_mul (8/(n:ℝ)^7) (20/Real.log (cutoff n)) (ν.real (S A))]
  rw [← labelMass_stable]
  simpa only [labelMass, R, S, ν, Finset.sum_add_distrib,← Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun A _ ↦ hlocal A)

end StableMatchingRefutation
