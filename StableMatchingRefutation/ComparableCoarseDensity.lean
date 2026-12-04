module

public import StableMatchingRefutation.TwoMark.PairDensity
import all StableMatchingRefutation.TwoMark.PairDensity

/-! # Two radial variables for comparable matchings (Lennon, §5.1)

When one orientation class is empty, its sum is identically zero, not a third
positive radial variable. The remaining two orthant laws bound the actual event. -/

@[expose] public section
open MeasureTheory Set StableMarriage
open scoped ENNReal
namespace StableMatchingRefutation

private theorem zero_card_pairUniformSumLaw (ι : Type*) [Fintype ι] (h : Fintype.card ι = 0) :
    pairUniformSumLaw ι = Measure.dirac 0 := by
  let : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
  simp [pairUniformSumLaw, Finset.univ_eq_empty, Measure.map_const]

/-- The one-sided orientation has a two-dimensional rather than three-dimensional radial bound. -/
theorem comparableOrientation_lintegral_le_radial {n u : ℕ} (μ ν : Matching n) (A : Finset (Fin n))
    (hu : (pairOrientedMovedMen μ ν A).card = u)
    (hv : (pairOrientedMovedMen μ ν (Finset.univ \ A)).card = 0)
    (hn : 0 < n) (hu₀ : 0 < u) (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in twoStableOrientationEvent μ ν A (A.image μ),
      f (jointFemaleAggregate (splitTwoMatchingScores μ ν x).1 (A.image μ)) ∂continuousScoreLaw n) ≤
      ENNReal.ofReal (Real.exp 72) * ∫⁻ w, ∫⁻ y, f (w,y,0) * pairRadialUpperKernel n u 0 (w, y, 0)
        ∂spouseRadialLaw u ∂spouseRadialLaw n := by
  let B := A.image μ
  have hI (m : Fin n) : μ m ∈ B ↔ m ∈ A := by simp [B]
  have hB := (pairCard_femaleGapClass μ ν A B hI).trans hu
  have hBc := (pairCard_femaleOtherGapClass μ ν A B hI).trans hv
  let g := (pairAggregateCutoff n).indicator f
  have hg : Measurable g := hf.indicator (measurableSet_pairAggregateCutoff n)
  let E := twoStableOrientationEvent μ ν A B
  let G := pairFemaleAggregateFromGaps (μ := μ) (ν := ν) B
  let F := f * pairRadialUpperKernel n u 0
  have hF : Measurable F := hf.mul (measurable_pairRadialUpperKernel n u 0)
  have hpres : MeasurePreserving (fun x ↦ (splitTwoMatchingScores μ ν x).1)
      (continuousScoreLaw n) (jointSpouseScoreLaw μ ν) :=
    measurePreserving_fst.comp (measurePreserving_splitTwoMatchingScores μ ν)
  have hL : (∫⁻ x in E, f (jointFemaleAggregate (splitTwoMatchingScores μ ν x).1 B) ∂continuousScoreLaw n) =
      ∫⁻ x in E, g (jointFemaleAggregate (splitTwoMatchingScores μ ν x).1 B) ∂continuousScoreLaw n := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (hpres.quasiMeasurePreserving.ae
      (ae_jointSpouseThresholdsUnit μ ν))] with x hx
    dsimp only [g]
    rw [Set.indicator_of_mem (jointFemaleAggregate_mem_cutoff hx B)]
  have hmul (s : ℝ × ℝ × ℝ) :
      g s * ENNReal.ofReal (Real.exp 72 * pairAggregateLaplace n u 0 s) =
      ENNReal.ofReal (Real.exp 72) * F s := by
    by_cases hs : s ∈ pairAggregateCutoff n
    · simp only [g, F, Pi.mul_apply, pairRadialUpperKernel, Set.indicator_of_mem hs,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      ac_rfl
    · simp only [g, F, Pi.mul_apply, pairRadialUpperKernel, Set.indicator_of_notMem hs, zero_mul, mul_zero]
  rw [hL]
  have h := continuousScoreLaw_lintegral_twoStableOrientation_le_gapAggregate μ ν A B hg
  dsimp only at h
  rw [hu, hv] at h
  refine h.trans ?_
  simp_rw [hmul]
  have hmeas : Measurable (fun z ↦ F (G z)) :=
    hF.comp (measurable_pairFemaleAggregateFromGaps μ ν B)
  rw [lintegral_const_mul _ hmeas]
  apply mul_le_mul_right
  change (∫⁻ z, F (G z) ∂pairOrderedSpouseLaw n (PairMovedWoman μ ν)) ≤ _
  rw [← lintegral_map hF (measurable_pairFemaleAggregateFromGaps μ ν B),
    map_pairFemaleAggregateFromGaps]
  rw [lintegral_prod _ hF.aemeasurable]
  have h₀ := pairUniformSumLaw_le_spouseRadialLaw (Fin n) (by simpa using hn)
  have h₁ := pairUniformSumLaw_le_spouseRadialLaw (PairFemaleGapClass μ ν B) (hB ▸ hu₀)
  have h₂ := zero_card_pairUniformSumLaw (PairFemaleOtherGapClass μ ν B) hBc
  rw [Fintype.card_fin] at h₀
  rw [hB] at h₁
  refine lintegral_mono' h₀ fun w ↦ ?_
  have hw : Measurable (fun t : ℝ × ℝ ↦ F (w, t)) := hF.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hw.aemeasurable]
  refine lintegral_mono' h₁ fun y ↦ ?_
  simp [h₂, F]

/-- The one-sided orientation has a two-dimensional rather than three-dimensional radial bound. -/
theorem comparableOrientation_le_radial {n u : ℕ} (μ ν : Matching n) (A : Finset (Fin n))
    (hu : (pairOrientedMovedMen μ ν A).card = u)
    (hv : (pairOrientedMovedMen μ ν (Finset.univ \ A)).card = 0)
    (hn : 0 < n) (hu₀ : 0 < u) :
    continuousScoreLaw n (twoStableOrientationEvent μ ν A (A.image μ)) ≤
      ENNReal.ofReal (Real.exp 72) * ∫⁻ w, ∫⁻ y, pairRadialUpperKernel n u 0 (w, y, 0)
        ∂spouseRadialLaw u ∂spouseRadialLaw n := by
  simpa using (comparableOrientation_lintegral_le_radial μ ν A hu hv hn hu₀
    (fun _ ↦ 1) measurable_const)

end StableMatchingRefutation

