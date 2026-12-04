module

public import Mathlib

/-! # Exact summation of the incomparable-pair envelope over a size coordinate -/

@[expose] public section

open Finset

namespace StableMatchingRefutation

/-- The falling-factorial envelope, without its common logarithmic prefactor. -/
noncomputable def sizeKernel (n u v : ℕ) : ℝ :=
  (n : ℝ)^3 / ((n-u : ℕ) * ((n-v : ℕ) : ℝ)) *
    (((n-u).descFactorial v : ℝ) / n.descFactorial v)

private theorem cast_desc {n k : ℕ} (h : k ≤ n) :
    (n.descFactorial k : ℝ) = (n.factorial : ℝ) / (n-k).factorial := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial h

private theorem cast_binom {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) / (k.factorial * ((n-k).factorial : ℝ)) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private theorem fact_step {n : ℕ} (h : 0 < n) :
    (n.factorial : ℝ) = (n : ℝ) * ↑(n-1).factorial := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp [Nat.factorial_succ]

theorem sizeKernel_binomial {n u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : u+v ≤ n) :
    sizeKernel n u v = (n : ℝ)^2 / u * ((n-v-1).choose (u-1) : ℝ) / ((n-1).choose u : ℝ) := by
  have hnu : 0 < n-u := by omega
  have hnv : 0 < n-v := by omega
  have hn : 0 < n := by omega
  unfold sizeKernel
  rw [cast_desc (show v ≤ n-u by omega), cast_desc (show v ≤ n by omega),
    cast_binom (show u-1 ≤ n-v-1 by omega), cast_binom (show u ≤ n-1 by omega),
    show n-v-1-(u-1) = n-u-v by omega, show n-1-u = n-u-1 by omega,
    fact_step (n := n) hn, fact_step (n := n-u) hnu, fact_step (n := n-v) hnv,
    fact_step (n := u) hu]
  field_simp

theorem sizeKernel_symmetric {n u v : ℕ} (hs : u+v ≤ n) :
    sizeKernel n u v = sizeKernel n v u := by
  unfold sizeKernel
  rw [cast_desc (show v ≤ n-u by omega), cast_desc (show v ≤ n by omega),
    cast_desc (show u ≤ n-v by omega), cast_desc (show u ≤ n by omega),
    show n-v-u = n-u-v by omega, mul_comm ((n-u : ℕ) : ℝ) ((n-v : ℕ) : ℝ)]
  congr 1
  field_simp

/-- Summing over all v=1,…,n-u gives exactly n²/u, including the last bin v=n-u. -/
theorem sizeKernel_row_sum {n u : ℕ} (hu : 0 < u) (hun : u < n) :
    ∑ j ∈ range (n-u), sizeKernel n u (j+1) = (n : ℝ)^2/u := by
  have hbin : ∑ j ∈ range (n-u), (n-(j+1)-1).choose (u-1) = (n-1).choose u := by
    rw [← Finset.sum_range_reflect]
    calc
      _ = ∑ j ∈ range (n-u), (j+(u-1)).choose (u-1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have := Finset.mem_range.mp hj
        congr 1
        omega
      _ = _ := by
        convert Nat.sum_range_add_choose (n-u-1) (u-1) using 2 <;> congr 1 <;> omega
  have hc : ((n-1).choose u : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show u ≤ n-1 by omega)).ne'
  calc
    _ = ∑ j ∈ range (n-u), (n : ℝ)^2/u * ((n-(j+1)-1).choose (u-1) : ℝ) /
        ((n-1).choose u : ℝ) := by
      exact Finset.sum_congr rfl fun j hj ↦ sizeKernel_binomial hu (by omega)
        (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum, hbin, mul_div_cancel_right₀ _ hc]

private theorem row_le (n i : ℕ) :
    ∑ j ∈ range (n-(i+1)), sizeKernel n (i+1) (j+1) ≤ (n : ℝ)^2 / (i+1) := by
  by_cases h : i+1 < n
  · simpa only [Nat.cast_add, Nat.cast_one] using (sizeKernel_row_sum (by omega) h).le
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    simp only [range_zero, sum_empty]
    positivity

private theorem reciprocal_sum (k : ℕ) :
    ∑ i ∈ range k, (((i : ℝ)+1)⁻¹) = harmonic k := by
  simp [harmonic]

/-- A whole block of rows costs at most n² times a difference of harmonic numbers. -/
theorem kernel_block_le (n a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, ∑ j ∈ range (n-(i+1)), sizeKernel n (i+1) (j+1) ≤
      (n : ℝ)^2 * ((harmonic b : ℝ) - harmonic a) := by
  refine (sum_le_sum (fun i _ ↦ row_le n i)).trans_eq ?_
  simp only [div_eq_mul_inv, ← mul_sum, sum_Ico_eq_sub _ hab, reciprocal_sum]
  ring

/-- For either coordinate, rows of sizes at most floor(t) or greater than n/t⁶ cost
at most n²(2 + 7 log t), for t ≥ 1. Including the boundary row floor(t) is harmless. -/
theorem kernel_exceptional_blocks_le (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 1 ≤ t) :
    (∑ i ∈ range ⌊t⌋₊, ∑ j ∈ range (n-(i+1)), sizeKernel n (i+1) (j+1)) +
    (∑ i ∈ Ico ⌊(n : ℝ)/t^6⌋₊ n, ∑ j ∈ range (n-(i+1)), sizeKernel n (i+1) (j+1)) ≤
      (n : ℝ)^2 * (2+7*Real.log t) := by
  have ht₀ : 0 < t := by linarith
  have hfloor : ⌊(n : ℝ)/t^6⌋₊ ≤ n := Nat.floor_le_of_le
    (div_le_self (by positivity) (one_le_pow₀ ht))
  have ha := kernel_block_le n 0 ⌊t⌋₊ (Nat.zero_le _)
  rw [Nat.Ico_zero_eq_range, harmonic_zero] at ha
  have hb := kernel_block_le n ⌊(n : ℝ)/t^6⌋₊ n hfloor
  apply (add_le_add ha hb).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hlow := log_le_harmonic_floor ((n : ℝ)/t^6) (by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlow
  linarith [harmonic_le_one_add_log n, harmonic_floor_le_one_add_log t ht]

end StableMatchingRefutation
