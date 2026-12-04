module
public import StableMatchingRefutation.ComparableCoarseIntegral

/-! # Coarse fixed-label comparable estimate (Lennon, §5.1, equation 5.1.10)

The multiplier bounds all choices of a base matching and a second matching with
the specified moved support size; the derangement fraction need not be used here. -/

@[expose] public section
open Set MeasureTheory StableMarriage
open scoped ENNReal
namespace StableMatchingRefutation

private theorem factorial_pred_coarse {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) = n * (n-1).factorial := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [Nat.factorial_succ]

/-- Coarse estimate for a single oriented labeled pair times the unrestricted label
multiplier, when the moved and common groups are both nonempty. -/
theorem comparable_labeled_coarse {n k : ℕ} (μ ν : Matching n) (A : Finset (Fin n))
    (hu : (pairOrientedMovedMen μ ν A).card = k)
    (hv : (pairOrientedMovedMen μ ν (Finset.univ \ A)).card = 0)
    (hk : 0 < k) (hkn : k < n) :
    ((n.factorial : ℝ)^2 / (n-k).factorial) *
      (continuousScoreLaw n).real (twoStableOrientationEvent μ ν A (A.image μ)) ≤
        Real.exp 72 * (1 + Real.log n) * n^2 / (n-k : ℕ) := by
  have hn := hk.trans hkn
  let C := (((n-1).factorial : ℝ) * (k-1).factorial)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlog : 0 ≤ 1 + Real.log n := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    linarith
  have h := (comparableOrientation_le_radial μ ν A hu hv hn hk).trans
    (mul_le_mul_right (comparable_radial_coarse_le hk hkn) _)
  rw [← ENNReal.ofReal_mul hlog, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    at h
  have hb : 0 ≤ pairSizeBetaFactor n k := by unfold pairSizeBetaFactor; positivity
  have hr := ENNReal.toReal_le_of_le_ofReal (by dsimp [C] at *; positivity) h
  refine (mul_le_mul_of_nonneg_left hr (show 0 ≤ (n.factorial : ℝ)^2 / (n-k).factorial by positivity)).trans_eq ?_
  dsimp only [C]
  rw [pairSizeBetaFactor, factorial_pred_coarse hn, factorial_pred_coarse (Nat.sub_pos_of_lt hkn)]
  field_simp

/-- When all workers move, the apparent singularity at zero common workers is
removable before the coarse bound is formed: the total contribution is only O(n²). -/
theorem comparable_labeled_coarse_endpoint {n : ℕ} (μ ν : Matching n) (A : Finset (Fin n))
    (hu : (pairOrientedMovedMen μ ν A).card = n)
    (hv : (pairOrientedMovedMen μ ν (Finset.univ \ A)).card = 0) (hn : 0 < n) :
    (n.factorial : ℝ)^2 * (continuousScoreLaw n).real
        (twoStableOrientationEvent μ ν A (A.image μ)) ≤ Real.exp 72 * n^2 := by
  have h := (comparableOrientation_le_radial μ ν A hu hv hn hn).trans
    (mul_le_mul_right (comparable_radial_coarse_endpoint_le hn) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  have hr := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  refine (mul_le_mul_of_nonneg_left hr (show 0 ≤ (n.factorial : ℝ)^2 by positivity)).trans_eq ?_
  rw [factorial_pred_coarse hn]
  field_simp

end StableMatchingRefutation
