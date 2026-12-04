module

public import StableMatchingRefutation.TwoMark.PairDensity

/-! # Sharp upper cost for the matched columns omitted from each row
Lennon (2007), equations (5.2.14) and (5.2.15). The bound is uniform
over the choice of the two permutations and the participating rows. -/

@[expose] public section

open Filter StableMarriage
open scoped Topology

namespace StableMatchingRefutation

theorem inv_one_sub_le_exp_div {x ρ : ℝ} (hx : 0 ≤ x) (hxρ : x ≤ ρ) (hρ : ρ < 1) :
    (1 - x)⁻¹ ≤ Real.exp (x / (1 - ρ)) := by
  have h₁ : 0 < 1-x := by linarith
  have h₂ : 0 < 1-ρ := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr h₁)
  calc
    _ = Real.exp (Real.log (1-x)⁻¹) := (Real.exp_log (inv_pos.mpr h₁)).symm
    _ ≤ _ := Real.exp_le_exp.mpr <| he.trans <| calc
      (1-x)⁻¹-1 = x/(1-x) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left hx h₂ (by linarith)

/-- Sharp upper bound for deleting both matched columns. The argument uses
their total normalized weight (at most two), not the number of rows. -/
theorem inv_unmarkedRowSum_product_le {n : ℕ} (A B : Matching n)
    (I : Finset (Fin n)) (y : Fin n → ℝ) {ρ : ℝ}
    (hy : ∀ j, 0 ≤ y j) (hs : 0 < ∑ j, y j) (hρ : ρ < 1)
    (hloss : ∀ i ∈ I, pairRowLoss A B i y ≤ ρ * (∑ j, y j)) :
    (∏ i ∈ I, (pairUnmarkedRowSum A B i y)⁻¹) ≤
      Real.exp (2 / (1 - ρ)) * ((∑ j, y j)⁻¹)^I.card := by
  let s := ∑ j, y j
  let z (i : Fin n) := pairRowLoss A B i y / s
  have hzn (i) : 0 ≤ z i := div_nonneg (Finset.sum_nonneg fun j _ ↦ hy j) hs.le
  have hzc (i) (hi : i ∈ I) : z i ≤ ρ := (div_le_iff₀ hs).mpr (hloss i hi)
  have hzsum : (∑ i ∈ I, z i) ≤ 2 := by
    simp only [z, ← Finset.sum_div]
    exact (div_le_iff₀ hs).mpr (pairRowLoss_sum_le A B I hy)
  have he (i) : pairUnmarkedRowSum A B i y = s * (1-z i) := by
    rw [pairUnmarkedRowSum_eq_sub]
    dsimp [z]; field_simp [show s ≠ 0 from hs.ne']; ring
  calc
    _ = (∏ i ∈ I, (1-z i)⁻¹) * (s⁻¹)^I.card := by
      simp_rw [he, mul_inv_rev]; rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (∏ i ∈ I, Real.exp (z i/(1-ρ))) * (s⁻¹)^I.card := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr hs.le) _)
      exact Finset.prod_le_prod₀ (fun i hi ↦ inv_nonneg.mpr (by linarith [hzc i hi]))
        (fun i hi ↦ inv_one_sub_le_exp_div (hzn i) (hzc i hi) hρ)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.sum_div]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right hzsum (by linarith))) (pow_nonneg (inv_nonneg.mpr hs.le) _)

/-- A coordinate cap suffices: each row deletes at most two coordinates. -/
theorem inv_unmarkedRowSum_product_of_max {n : ℕ} (A B : Matching n) (I : Finset (Fin n))
    (y : Fin n → ℝ) {τ : ℝ} (hy : ∀ j, 0 ≤ y j) (hs : 0 < ∑ j, y j) (hτ : 2*τ < 1)
    (hcap : ∀ j, y j ≤ τ * (∑ k, y k)) :
    (∏ i ∈ I, (pairUnmarkedRowSum A B i y)⁻¹) ≤
      Real.exp (2 / (1 - 2*τ)) * ((∑ j, y j)⁻¹)^I.card := by
  apply inv_unmarkedRowSum_product_le A B I y hy hs hτ
  intro i _
  linarith [pairRowLoss_le_two_scores A B i hy, hcap (A i), hcap (B i)]

/-- Two row families with vanishing normalized coordinate caps cost at most
the following explicit factor, which converges to exp(4). -/
theorem tendsto_two_omission_factors {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.exp (2/(1-2*a n)) * Real.exp (2/(1-2*b n))) atTop (𝓝 (Real.exp 4)) := by
  have hf {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n ↦ Real.exp (2/(1-2*f n))) atTop (𝓝 (Real.exp 2)) := by
    have hh : Tendsto (fun n ↦ 2/(1-2*f n)) atTop (𝓝 ((2:ℝ)/(1-2*0))) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div
        (tendsto_const_nhds.sub (hf.const_mul (2 : ℝ))) (by norm_num)
    have hh' : Tendsto (fun n ↦ 2/(1-2*f n)) atTop (𝓝 2) := by simpa only [mul_zero, sub_zero, div_one] using hh
    exact (Real.continuous_exp.tendsto (2:ℝ)).comp hh'
  simpa only [← Real.exp_add, show (2:ℝ)+2=4 by norm_num] using (hf ha).mul (hf hb)

end StableMatchingRefutation
