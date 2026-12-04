module
public import StableMatchingRefutation.TwoMark.ComparableRowOmissions
public import StableMatchingRefutation.ComparableSharpFactor
public import StableMatchingRefutation.ComparableLabelsRowBounds
public import StableMatchingRefutation.ComparableRowCorrections

/-! # Combining fixed-label row estimates on the typical angular sector -/

@[expose] public section

open MeasureTheory StableMarriage Finset
open scoped ENNReal

namespace StableMatchingRefutation

/-- On capped arrays, all inverse-rate factors cost at most the two omission factors. A
uniform bound on each quadratic penalty absorbs the row Taylor remainders into the sum. -/
theorem comparable_sharp_product_of_rowBounds {n : ℕ} (A B : Matching n) (M : Finset (Fin n))
    (U V : Fin n → ℝ) (hU : ∀ j, 0 ≤ U j) (hV : ∀ j, 0 ≤ V j)
    (hS : 0 < ∑ j, U j) (hT : 0 < ∑ j, V j)
    {τ δ L : ℝ} (hτ : 2*τ < 1) (hδ : 48*δ ≤ 1)
    (huc : ∀ j, U j ≤ τ * (∑ j, U j)) (hvc : ∀ j, V j ≤ τ * (∑ j, V j))
    (Q : Fin n → ℝ) (hq : ∀ i, Q i ∈ Set.Icc 0 δ) (hL : L ≤ ∑ i, Q i)
    (R : Fin n → ℝ≥0∞)
    (hrow : ∀ i, R i ≤ ENNReal.ofReal ((pairUnmarkedRowSum A B i U)⁻¹ *
      (if i ∈ M then (pairUnmarkedRowSum A B i V)⁻¹ else 1) * Real.exp (-(Q i)+48*(Q i)^2))) :
    (∏ i, R i) ≤ ENNReal.ofReal (Real.exp (4 / (1-2*τ) - (1-48*δ)*L) *
      ((∑ j, U j)⁻¹)^n * ((∑ j, V j)⁻¹)^M.card) := by
  classical
  let a (i : Fin n) := (pairUnmarkedRowSum A B i U)⁻¹
  let b (i : Fin n) := (pairUnmarkedRowSum A B i V)⁻¹
  let c (i : Fin n) := if i ∈ M then b i else 1
  let e (i : Fin n) := -(Q i)+48*(Q i)^2
  have ha (i) : 0 ≤ a i := inv_nonneg.mpr (sum_nonneg fun j _ ↦ hU j)
  have hb (i) : 0 ≤ b i := inv_nonneg.mpr (sum_nonneg fun j _ ↦ hV j)
  have hc (i) : 0 ≤ c i := by change 0 ≤ if i ∈ M then b i else 1; split <;> first | exact hb i | norm_num
  have hr := Finset.prod_le_prod (fun (i : Fin n) (_ : i ∈ univ) ↦ hrow i)
  change _ ≤ ∏ i, ENNReal.ofReal (a i * c i * Real.exp (e i)) at hr
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (mul_nonneg (ha i) (hc i))
    (Real.exp_pos _).le)] at hr
  apply hr.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [prod_mul_distrib, prod_mul_distrib, ← Real.exp_sum]
  have hc' : ∏ i, c i = ∏ i ∈ M, b i := by simp [c, prod_ite_mem]
  rw [hc']
  have hu' := inv_unmarkedRowSum_product_of_max A B univ U hU hS hτ huc
  have hv' := inv_unmarkedRowSum_product_of_max A B M V hV hT hτ hvc
  simp only [card_univ, Fintype.card_fin] at hu'
  have hqsum : ∑ i, e i ≤ -(1-48*δ)*L := calc
    _ ≤ ∑ i, -(1-48*δ)*Q i := sum_le_sum fun i _ ↦ by
      dsimp [e]; nlinarith only [mul_nonneg (hq i).1 (sub_nonneg.mpr (hq i).2)]
    _ = -(1-48*δ) * ∑ i, Q i := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonpos_left hL (by linarith)
  calc
    _ ≤ (Real.exp (2/(1-2*τ))*((∑ j, U j)⁻¹)^n) *
        (Real.exp (2/(1-2*τ))*((∑ j, V j)⁻¹)^M.card) * Real.exp (-(1-48*δ)*L) :=
      mul_le_mul (mul_le_mul hu' hv' (prod_nonneg fun i _ ↦ hb i)
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg (inv_nonneg.mpr hS.le) _)))
        (Real.exp_le_exp.mpr hqsum) (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [show 4/(1-2*τ)-(1-48*δ)*L = 2/(1-2*τ)+2/(1-2*τ)+(-(1-48*δ)*L) by ring,
        Real.exp_add, Real.exp_add]; ring

private theorem rowOff_eq_complement {n : ℕ} (A B : Matching n) (i : Fin n) :
    comparableRowOff A B i = univ \ pairOmittedWomen A B i := by
  ext j
  simp [comparableRowOff, JointSpouseCell, pairOmittedWomen, eq_comm]

private theorem unmarked_scale {n : ℕ} (A B : Matching n) (i : Fin n) (s : ℝ) (w : Fin n → ℝ) :
    pairUnmarkedRowSum A B i (fun j ↦ s * w j) = s * pairUnmarkedRowSum A B i w := by
  simp only [pairUnmarkedRowSum, mul_sum]

/-- Every actual fixed female array on the typical angular sector obeys the sharp row
product bound. The two rate identities express the polar coordinates of this array. -/
theorem comparableRows_product_le_bulk {n m : ℕ} (A B : Matching n) (y : ComparableRows n)
    (M : Finset (Fin n)) (hM : ∀ i, i ∈ M ↔ A i ≠ B i) (hcard : M.card = m)
    (e : Fin m ↪ Fin n) (p : Fin n → ℝ) (q : Fin m → ℝ) {x ξ α ε : ℝ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hx : 0 < x) (hξ : 0 < ξ) (ha : α ∈ Set.Icc 0 1)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1)
    (hy : ∀ j, (y j).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (y j).2 ∈ Set.Icc (0 : ℝ) 1)
    (hU : ∀ j, comparableWorse A.symm B.symm j (y j) = x * comparableMixedDirection e α p q j)
    (hV : ∀ j, (y j).1 = ξ * p j)
    (hbulk : (p,q) ∈ comparableAngularBulk e ε) (hτ : 2 * comparableAngleCap n < 1)
    (hδ : 48 * (3 * comparableAngleCap n / (1-2*comparableAngleCap n)) ≤ 1) :
    (∏ i : Fin n, ∫⁻ t in comparableRowDomain A B i,
      comparableRawRow A B y i t ∂unitScorePairLaw) ≤
      ENNReal.ofReal (comparableSharpFactor n m α ε * (x⁻¹)^n * (ξ⁻¹)^m) := by
  let r := comparableMixedDirection e α p q
  let U (j) := x * r j
  let V (j) := ξ * p j
  let τ := comparableAngleCap n
  let Q := comparableNormalizedRowCost A B M p r
  have ht : 0 ≤ τ := by dsimp [τ, comparableAngleCap]; positivity
  have hr := comparableMixedDirection_nonneg e ha hp hq
  have hr1 := sum_comparableMixedDirection_eq_one e α hp1 hq1
  have hrmax := comparableMixedDirection_le_cap e ha hbulk.1 ht
  have hUs : ∑ j, U j = x := by simp only [U, r, ← mul_sum, hr1, mul_one]
  have hVs : ∑ j, V j = ξ := by simp only [V, ← mul_sum, hp1, mul_one]
  have hcost := comparable_mixture_rowCosts_ge_typical A B M e hcard hm hn p q (ε := ε) ha hp hq hp1 hq1
    (by linarith [(abs_le.mp hbulk.2.1).1]) (by linarith [(abs_le.mp hbulk.2.2.1).1])
    (by linarith [(abs_le.mp hbulk.2.2.2).1])
  have hcap := comparableNormalizedRowCost_le_cap A B M e p q ha hp hq hp1 hq1 hbulk.1 ht
    (by linarith)
  suffices H : _ ≤ ENNReal.ofReal (comparableSharpFactor n m α ε *
      ((∑ j, U j)⁻¹)^n * ((∑ j, V j)⁻¹)^M.card) by simpa only [hUs, hVs, hcard] using H
  apply comparable_sharp_product_of_rowBounds A B M U V (fun j ↦ mul_nonneg hx.le (hr j))
    (fun j ↦ mul_nonneg hξ.le (hp j)) (hUs ▸ hx) (hVs ▸ hξ) hτ hδ
    (fun j ↦ by rw [hUs, mul_comm τ]; exact mul_le_mul_of_nonneg_left (hrmax j) hx.le)
    (fun j ↦ by rw [hVs, mul_comm τ]; exact mul_le_mul_of_nonneg_left (hbulk.1.1 j) hξ.le)
    Q hcap
  · exact hcost
  intro i
  let S := pairUnmarkedRowSum A B i U
  let T := pairUnmarkedRowSum A B i V
  have hS : S = x * pairUnmarkedRowSum A B i r := unmarked_scale A B i x r
  have hT : T = ξ * pairUnmarkedRowSum A B i p := unmarked_scale A B i ξ p
  have pos (w : Fin n → ℝ) (hw : ∑ j, w j = 1) (hmax : ∀ j, w j ≤ τ) :
      0 < pairUnmarkedRowSum A B i w :=
    lt_of_lt_of_le (by linarith : 0 < 1-2*τ)
      (sum_compl_ge_of_comparableCap w hw hmax _ Finset.card_le_two ht)
  have hSp : 0 < S := hS ▸ mul_pos hx (pos r hr1 hrmax)
  have hTp : 0 < T := hT ▸ mul_pos hξ (pos p hp1 hbulk.1.1)
  have off := rowOff_eq_complement A B i
  have H := lintegral_comparableRawRow_le A B y i (fun j _ ↦ hy j)
    (S := S) (T := T) (by simp only [off,hU]; rfl) (by simp only [off,hV]; rfl)
    hSp (fun _ ↦ hTp)
  have hu (j) : comparableWorse A.symm B.symm j (y j) / S = comparableRenorm A B i r j := by
    rw [hU, hS, mul_div_mul_left _ _ hx.ne']; rfl
  have hv (j) : (y j).1 / T = comparableRenorm A B i p j := by
    rw [hV, hT, mul_div_mul_left _ _ hξ.ne']; rfl
  have hqc : comparableLabeledRowPenalty A B y i S T = Q i := by
    by_cases hi : A i = B i <;>
      simp [comparableLabeledRowPenalty, Q, comparableNormalizedRowCost, hM, hi,
        comparableRowPenalty, off, pairUnmarkedRowSum, hu, hv, add_assoc]
  rw [hqc] at H
  by_cases hi : A i = B i
  · have hnot : i ∉ M := fun h ↦ (hM i).mp h hi
    simpa only [ite_eq_left hi, ite_eq_right hnot, mul_one] using H
  · have hin := (hM i).mpr hi
    simpa only [ite_eq_right hi, ite_eq_left hin, mul_inv_rev, mul_comm T⁻¹ S⁻¹] using H

end StableMatchingRefutation
