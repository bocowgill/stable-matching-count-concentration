module

public import StableMatchingRefutation.ComparablePolarGap
public import StableMatchingRefutation.ComparableLabelsRows

/-! # Actual comparable-pair score mass in polar coordinates -/

@[expose] public section

open MeasureTheory Set StableMarriage
open scoped ENNReal
namespace StableMatchingRefutation
namespace ComparablePolar

/-- Relabel the moved women while preserving their original positions in the market. -/
def movedEmbedding {n m : ℕ} {μ ν : Matching n} (e : Fin m ≃ PairMovedWoman μ ν) :
    Fin m ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)

/-- The physical conditional-row product, with its original score cutoffs. -/
noncomputable def rowIntegrand {n m : ℕ} (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν) :=
  gapIntegrand (fun j : PairMovedWoman μ ν ↦ j.val) e (comparableGapRowProduct μ ν)

theorem measurable_rowIntegrand {n m : ℕ} (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν) :
    Measurable (rowIntegrand μ ν e) := measurable_gapIntegrand _ _ (measurable_comparableGapRowProduct _ _)

/-- Exact full-orientation score probability, as an orthant integral of the masked row product. -/
theorem measure_full_orientation_eq_orthant {n m : ℕ} (μ ν : Matching n)
    (e : Fin m ≃ PairMovedWoman μ ν) :
    continuousScoreLaw n (twoStableOrientationEvent μ ν Finset.univ Finset.univ) =
      ∫⁻ x, rowIntegrand μ ν e x ∂(orthant n).prod (orthant m) := by
  rw [measure_full_orientation_eq_compressed_rows]
  exact lintegral_orderedGap_reindex _ e (measurable_comparableGapRowProduct _ _)

/-- Exact full-orientation score probability with explicit two radial densities and
independent simplex angles. No upper face has been discarded. -/
theorem measure_full_orientation_eq_polar {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν) :
    continuousScoreLaw n (twoStableOrientationEvent μ ν Finset.univ Finset.univ) =
      ∫⁻ s in Ioi (0 : ℝ), density n s * ∫⁻ t in Ioi (0 : ℝ), density m t *
        ∫⁻ a, rowIntegrand μ ν e (decode s t a) ∂angles n m := by
  rw [measure_full_orientation_eq_orthant μ ν e]
  exact lintegral_twoOrthants_density hn hm (measurable_rowIntegrand μ ν e)

/-- Exact real-valued better-base probability, with the same reindexed integrand. -/
theorem betterBaseProb_eq_polar {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {μ ν : Matching n} (h : μ ≠ ν) (e : Fin m ≃ PairMovedWoman μ ν) :
    betterBaseProb μ ν =
      (∫⁻ s in Ioi (0 : ℝ), density n s * ∫⁻ t in Ioi (0 : ℝ), density m t *
        ∫⁻ a, rowIntegrand μ ν e (decode s t a) ∂angles n m).toReal := by
  rw [betterBaseProb_eq_full_orientation h, measureReal_def, measure_full_orientation_eq_polar hn hm μ ν e]

end ComparablePolar
end StableMatchingRefutation
