module

public import Mathlib

/-! # Deterministic size sum for comparable stable pairs

Craig Lennon, *On the Likely Number of Stable Marriages* (2007), §5.2:
the sum between (5.2.21) and (5.2.22), with complementary size `k = n - μ`.
-/

@[expose] public section

namespace StableMatchingRefutation

open Finset Filter Topology

/-- The full logarithmic size sum, including the zero-weight term at size one. -/
noncomputable def comparableLogSizeSum (n : ℕ) : ℝ :=
  ∑ i ∈ range n, Real.log ((i : ℝ) + 1) * ((i : ℝ) + 1)⁻¹

/-- Finite squeeze obtained by telescoping squares of harmonic numbers. -/
theorem comparableLogSizeSum_harmonic (n : ℕ) :
    (harmonic n : ℝ) ^ 2 / 2 - harmonic n ≤ comparableLogSizeSum n ∧
    comparableLogSizeSum n ≤ (harmonic n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp [comparableLogSizeSum]
  | succ n ih =>
    have hlo := harmonic_le_one_add_log (n + 1)
    have hhi := log_add_one_le_harmonic n
    simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one] at hlo ⊢
    simp only [Nat.cast_add, Nat.cast_one] at hhi
    rw [comparableLogSizeSum, sum_range_succ]
    change _ ≤ comparableLogSizeSum n + _ ∧ comparableLogSizeSum n + _ ≤ _
    have hz : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    constructor
    · nlinarith [ih.1, mul_le_mul_of_nonneg_right hlo hz, sq_nonneg ((n : ℝ) + 1)⁻¹]
    · nlinarith [ih.2, mul_le_mul_of_nonneg_right hhi hz, sq_nonneg ((n : ℝ) + 1)⁻¹]

private theorem comparableLog_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The coefficient is sharp on the full size range. -/
theorem tendsto_comparableLogSizeSum_div_log_sq :
    Tendsto (fun n : ℕ ↦ comparableLogSizeSum n / (Real.log n)^2) atTop (𝓝 (1 / 2)) := by
  have hratio : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) / Real.log n) atTop (𝓝 1) := by
    have h := (Real.tendsto_harmonic_sub_log.div_atTop comparableLog_atTop).add_const 1
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [comparableLog_atTop.eventually_gt_atTop 0] with n hn
    rw [sub_div, div_self hn.ne']
    ring
  have hupper : Tendsto (fun n : ℕ ↦ ((harmonic n : ℝ) / Real.log n)^2 / 2)
      atTop (𝓝 (1 / 2)) := by simpa using (hratio.pow 2).div_const 2
  have hlower := hupper.sub (hratio.div_atTop comparableLog_atTop)
  simp only [sub_zero] at hlower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards with n
    convert! div_le_div_of_nonneg_right (comparableLogSizeSum_harmonic n).1
      (sq_nonneg (Real.log n)) using 1
    ring
  · filter_upwards with n
    simpa [div_pow, div_right_comm] using
      (div_le_div_of_nonneg_right (comparableLogSizeSum_harmonic n).2
        (sq_nonneg (Real.log n)))

/-- Reindex the full sum by the complementary size itself rather than its predecessor. -/
theorem comparableLogSizeSum_eq_Icc (n : ℕ) :
    comparableLogSizeSum n = ∑ k ∈ Icc 1 n, Real.log k / k := by
  rw [comparableLogSizeSum, range_eq_Ico,
    ← show ∑ k ∈ Ico (0 + 1) (n + 1), Real.log k / k =
      ∑ i ∈ Ico 0 n, Real.log ((i : ℝ) + 1) * ((i : ℝ) + 1)⁻¹ by
        simpa [div_eq_mul_inv] using
          (sum_Ico_add' (fun k : ℕ ↦ Real.log k / k) 0 n (c := 1)).symm]
  simp [Ico_add_one_right_eq_Icc]

/-- Any subrange of nonzero complementary sizes satisfies the same sharp upper envelope. -/
theorem comparableLogSizeSum_subset {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 n) :
    ∑ k ∈ s, Real.log k / k ≤ comparableLogSizeSum n := by
  rw [comparableLogSizeSum_eq_Icc]
  exact sum_le_sum_of_subset_of_nonneg hs fun i hi _ ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hi).1)) (Nat.cast_nonneg i)

/-- The radial log-width in (5.2.20) is at most `log k` in the central range.
Here `m = μ - 1` and `k = n - μ`; the hypotheses avoid all large-`n` notation. -/
theorem comparableRadialLogWidth_le {n m k : ℝ}
    (hm : 0 < m) (hn : n ≤ 2 * m) (hk : 1 ≤ k) (hlog : 2 ≤ Real.log n)
    (hnpos : 0 < n) :
    Real.log ((n / (Real.log n)^2) / (m / (k + 1))) ≤ Real.log k := by
  have ht : 0 < k + 1 := by linarith
  have hsq : 4 ≤ (Real.log n)^2 := by nlinarith [sq_nonneg (Real.log n - 2)]
  apply Real.log_le_log (by positivity)
  apply (div_le_iff₀ (div_pos hm ht)).2
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) ht]
  calc n * (k + 1) ≤ (2 * m) * (2 * k) :=
        mul_le_mul hn (by linarith) ht.le (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg (by linarith : 0 ≤ k) hm.le)]

private theorem comparableHarmonic_pred (s : ℕ) :
    (harmonic s : ℝ) ≤ harmonic (s-1) + 1 := by
  cases s with
  | zero => simp
  | succ s =>
    simp only [Nat.add_one_sub_one, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_add, Nat.cast_one, add_le_add_iff_left]
    exact inv_le_one_of_one_le₀ (by norm_cast; omega)

/-- Size-tail bound for the coarse `1/k` envelope in (5.1.10). We include the
right boundary size `k = floor(n/t)`, to allow the shift by one in Lennon's cutoff. -/
theorem comparableExceptionalReciprocal_le (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 1 ≤ t) :
    (∑ i ∈ range ⌊t⌋₊, ((i : ℝ)+1)⁻¹) +
      (∑ i ∈ Ico (⌊(n : ℝ)/t⌋₊-1) n, ((i : ℝ)+1)⁻¹) ≤ 3 + 2*Real.log t := by
  have hf : ⌊(n : ℝ)/t⌋₊ ≤ n := Nat.floor_le_of_le (div_le_self (by positivity) ht)
  have hr : ∀ k : ℕ, (∑ i ∈ range k, ((i : ℝ)+1)⁻¹) = harmonic k := by
    intro k; simp [harmonic]
  rw [sum_Ico_eq_sub _ (by omega), hr, hr, hr]
  have hfloor := log_le_harmonic_floor ((n : ℝ)/t) (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hfloor
  linarith [harmonic_le_one_add_log n, harmonic_floor_le_one_add_log t ht,
    comparableHarmonic_pred ⌊(n : ℝ)/t⌋₊]

/-- If `δₙ → 0`, the rough reciprocal-size envelope outside the central power
window is negligible after division by `log n`. This covers, in particular, all
Lennon cutoffs `δₙ = (log n)^(-β)` with `0 < β < 1`. -/
theorem tendsto_comparableExceptionalReciprocal_div_log {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ᶠ n in atTop, 0 ≤ δ n) :
    Tendsto (fun n : ℕ ↦
      ((∑ i ∈ range ⌊(n : ℝ)^(δ n)⌋₊, ((i : ℝ)+1)⁻¹) +
        ∑ i ∈ Ico (⌊(n : ℝ)/(n : ℝ)^(δ n)⌋₊-1) n, ((i : ℝ)+1)⁻¹) / Real.log n)
      atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ ↦ 3 / Real.log n + 2 * δ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop comparableLog_atTop |>.add
      (hδ.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [comparableLog_atTop.eventually_gt_atTop 0] with n hn
    positivity
  · filter_upwards [comparableLog_atTop.eventually_gt_atTop 0, eventually_gt_atTop 1,
      hδpos] with n hlog hn hδn
    have hnt : 1 ≤ (n : ℝ) := by exact_mod_cast hn.le
    have mt := comparableExceptionalReciprocal_le n (by omega : 0 < n)
      (Real.one_le_rpow hnt hδn)
    have hc := (div_le_div_of_nonneg_right mt hlog.le)
    rw [Real.log_rpow (by positivity)] at hc
    refine hc.trans_eq ?_
    field_simp

end StableMatchingRefutation
