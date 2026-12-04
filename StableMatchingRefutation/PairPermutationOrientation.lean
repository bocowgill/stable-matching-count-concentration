module

public import StableMatchingRefutation.PairPermutationTail
public import StableMatchingRefutation.TwoMark.OrientationCounting

/-! # Exceptional short-cycle tests in the labeled-pair counting envelope -/

@[expose] public section

open scoped ENNReal
namespace StableMatchingRefutation
open PairPermutation

/-- An exceptional cycle type on the first orientation side reduces the bin's count. -/
theorem card_labeledOrientationPairs_badLabel_left_le {n u v L : ℕ} (hs : u + v ≤ n)
    (hL : 2 ≤ L) (hu : L ≤ u) (hlog : 20 ≤ Real.log (L : ℝ)) :
    (Nat.card (LabeledOrientationPairs n u v (BadLabelType L) (fun _ ↦ True)) : ℝ≥0∞) ≤
      ((n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial) * ENNReal.ofReal (badLabelBound L) := by
  have h := card_labeledOrientationPairs_le_cycleTypeFractions hs (BadLabelType L) (fun _ ↦ True)
  rw [orientationCycleTypeFraction_true, mul_one] at h
  exact h.trans (mul_le_mul_right (badLabelType_fraction_ennreal hL hu hlog) _)

/-- An exceptional cycle type on the second orientation side reduces the bin's count. -/
theorem card_labeledOrientationPairs_badLabel_right_le {n u v L : ℕ} (hs : u + v ≤ n)
    (hL : 2 ≤ L) (hv : L ≤ v) (hlog : 20 ≤ Real.log (L : ℝ)) :
    (Nat.card (LabeledOrientationPairs n u v (fun _ ↦ True) (BadLabelType L)) : ℝ≥0∞) ≤
      ((n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial) * ENNReal.ofReal (badLabelBound L) := by
  have h := card_labeledOrientationPairs_le_cycleTypeFractions hs (fun _ ↦ True) (BadLabelType L)
  rw [orientationCycleTypeFraction_true, mul_one] at h
  exact h.trans (mul_le_mul_right (badLabelType_fraction_ennreal hL hv hlog) _)

end StableMatchingRefutation
