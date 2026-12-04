module
public import StableMatchingRefutation.ComparableCoarse
public import StableMatchingRefutation.TwoMark.PaperUpper

/-! # From a fixed-label beta integral to the sharp comparable size bound -/

@[expose] public section
open Filter
open scoped Topology
namespace StableMatchingRefutation

theorem comparable_factorial_beta_cancel {n m k : ℕ} (h : m + k = n) (hm : 0 < m) (hk : 0 < k) :
    ((n.factorial : ℝ)^2 / k.factorial) *
      ((((n-1).factorial : ℝ) * (m-1).factorial)⁻¹ *
        (((k-1).factorial : ℝ) * (m-1).factorial / (n-1).factorial)) = (n:ℝ)^2/k := by
  have aux (j : ℕ) (hj : 0 < j) : (j.factorial : ℝ) = j*(j-1).factorial := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp [Nat.factorial_succ]
  rw [aux n (by omega), aux k hk]
  field_simp

theorem threeError_to_size {n k c C e : ℝ} (ht : 1 ≤ Real.log n) (hk : 1 ≤ k)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (he : 0 ≤ e) :
    (c+C*e)*(1+Real.log (1+k)) + C*(1+(1+Real.log n)/Real.log n) ≤
      (c+C*e)*Real.log k + (2*(c+C*e)+3*C) := by
  have hk₀ : 0 < k := by linarith
  have hℓ : Real.log (1+k) ≤ 1+Real.log k := by
    calc
      _ ≤ Real.log (2*k) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log k := Real.log_mul (by norm_num) hk₀.ne'
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₂ : (1+Real.log n)/Real.log n ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  nlinarith [mul_nonneg (add_nonneg hc (mul_nonneg hC he)) (sub_nonneg.mpr hℓ),
    mul_nonneg hC (sub_nonneg.mpr h₂)]

theorem comparable_sector_scale {n m k : ℕ} (h : m + k = n) (hm : 0 < m) (hk : 0 < k)
    {c C e P : ℝ} (hc : 0≤c) (hC : 0≤C) (he : 0≤e) (ht : 1 ≤ Real.log n)
    (hp : P ≤ ((((n-1).factorial : ℝ) * (m-1).factorial)⁻¹ *
      (((k-1).factorial : ℝ) * (m-1).factorial / (n-1).factorial)) *
      ((c+C*e)*(1+Real.log (1+(k:ℝ))) + C*(1+(1+Real.log n)/Real.log n))) :
    ((n.factorial : ℝ)^2 / k.factorial) * P ≤
      (n:ℝ)^2 * (((c+C*e)*Real.log k+(2*(c+C*e)+3*C)) / k) := by
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (n.factorial:ℝ)^2/k.factorial)
    _ = _ := by rw [← mul_assoc, comparable_factorial_beta_cancel h hm hk]
    _ ≤ ((n:ℝ)^2/k)*((c+C*e)*Real.log k+(2*(c+C*e)+3*C)) :=
      mul_le_mul_of_nonneg_left (threeError_to_size ht (by exact_mod_cast hk : 1 ≤ (k:ℝ)) hc hC he)
        (by positivity)
    _ = _ := by ring

theorem tendsto_sector_coefficients {c e : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (Real.exp (-1))))
    (he : Tendsto e atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun n ↦ c n+C*e n) atTop (𝓝 (Real.exp (-1))) ∧
    Tendsto (fun n : ℕ ↦ (2*(c n+C*e n)+3*C)/Real.log n) atTop (𝓝 0) := by
  have ha : Tendsto (fun n ↦ c n+C*e n) atTop (𝓝 (Real.exp (-1))) := by
    simpa only [mul_zero,add_zero] using hc.add (he.const_mul C)
  have hb := (ha.const_mul (2:ℝ)).add_const (3*C)
  exact ⟨ha, hb.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)⟩

end StableMatchingRefutation
