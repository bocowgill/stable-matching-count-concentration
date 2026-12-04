module

public import StableMatchingRefutation.ComparableQuadraticRow
public import StableMatchingRefutation.ComparableLabelsRows

/-! # The sharp quadratic estimate on the actual labeled comparable rows -/

@[expose] public section

open MeasureTheory StableMarriage Set
open scoped ENNReal BigOperators
namespace StableMatchingRefutation
noncomputable section
variable {n : ℕ}

/-- Normalized quadratic penalty of an actual row, with both spouse columns removed. -/
def comparableLabeledRowPenalty (μ ν : Matching n) (y : ComparableRows n)
    (i : Fin n) (S T : ℝ) : ℝ :=
  let I := comparableRowOff μ ν i
  let u := fun j ↦ comparableWorse μ.symm ν.symm j (y j) / S
  if μ i = ν i then ∑ j ∈ I, (u j)^2 else
    comparableRowPenalty I u (fun j ↦ (y j).1 / T)

/-- Pointwise in the fixed female scores: the exact row probability is at most the
reciprocal retained rates times the quadratic exponential, with a uniform error. -/
theorem lintegral_comparableRawRow_le (μ ν : Matching n) (y : ComparableRows n) (i : Fin n)
    (hy : ∀ j ∈ comparableRowOff μ ν i, (y j).1 ∈ Icc (0 : ℝ) 1 ∧ (y j).2 ∈ Icc (0 : ℝ) 1)
    {S T : ℝ} (hS : ∑ j ∈ comparableRowOff μ ν i, comparableWorse μ.symm ν.symm j (y j) = S)
    (hT : ∑ j ∈ comparableRowOff μ ν i, (y j).1 = T) (hSp : 0 < S)
    (hTp : μ i ≠ ν i → 0 < T) :
    (∫⁻ t in comparableRowDomain μ ν i, comparableRawRow μ ν y i t ∂unitScorePairLaw) ≤
      ENNReal.ofReal ((if μ i = ν i then S⁻¹ else (S*T)⁻¹) *
        Real.exp (-(comparableLabeledRowPenalty μ ν y i S T) +
          48 * (comparableLabeledRowPenalty μ ν y i S T)^2)) := by
  let I := comparableRowOff μ ν i
  let U := fun j ↦ comparableWorse μ.symm ν.symm j (y j)
  let V := fun j ↦ (y j).1
  have hU (j) (hj : j ∈ I) : U j ∈ Icc (0 : ℝ) 1 := by
    dsimp [U, comparableWorse]
    split <;> first | exact (hy j hj).1 | exact (hy j hj).2
  by_cases hi : μ i = ν i
  · have hh := lintegral_comparableCommonRow_unitScores_le I U hU hS hSp
    have hd : comparableRowDomain μ ν i = univ := by ext t; simp [comparableRowDomain, comparableWorse, hi]
    have hf (t : ℝ × ℝ) : comparableRawRow μ ν y i t = ∏ j ∈ I, (1 - ENNReal.ofReal (t.1 * U j)) := by
      simp [comparableRawRow, comparableWorse, hi, I, U]
    rw [hd, Measure.restrict_univ, ite_eq_left hi]
    simp_rw [hf]
    apply hh.trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hSp.le)
    apply Real.exp_le_exp.mpr
    simp only [comparableLabeledRowPenalty, ite_eq_left hi]
    change -_ + 3 * (∑ j ∈ I, (U j / S)^2)^2 ≤ -_ + 48 * (∑ j ∈ I, (U j / S)^2)^2
    nlinarith [sq_nonneg (∑ j ∈ I, (U j / S)^2)]
  · have hh := lintegral_comparableRow_unitScores_le I U V hU (fun j hj ↦ (hy j hj).1)
      hS hT hSp (hTp hi)
    have hd : comparableRowDomain μ ν i = {z : ℝ × ℝ | z.1 ≤ z.2} := by
      ext z; simp [comparableRowDomain, comparableWorse, hi]
    have hf (t : ℝ × ℝ) : comparableRawRow μ ν y i t =
        ∏ j ∈ I, (1 - ENNReal.ofReal (t.1 * U j + (t.2 - t.1) * V j)) := by
      simp [comparableRawRow, comparableWorse, hi, I, U, V]
    rw [hd, ite_eq_right hi]
    simp_rw [hf]
    simpa only [comparableLabeledRowPenalty, ite_eq_right hi] using hh

end
end StableMatchingRefutation
