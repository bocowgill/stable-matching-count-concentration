module

public import StableMatchingRefutation.ComparableSharpFactor

/-! # Uniform sharp comparable prefactor on the central radial window

There is one scalar upper bound, independent of the moved size and the radial ratio,
whose limit is exp(-1). The shrinking angular tolerance is explicitly 1/log n.
-/

@[expose] public section

open Filter
open scoped Topology

namespace StableMatchingRefutation

noncomputable def comparableCentralTolerance (n : ℕ) : ℝ := (Real.log n)⁻¹

noncomputable def comparableCentralCoeff (n : ℕ) : ℝ :=
  1 - comparableCentralTolerance n - 2 / n

noncomputable def comparableCentralQuadratic (n : ℕ) : ℝ :=
  let ε := comparableCentralTolerance n
  comparableCentralCoeff n * (2-ε) + comparableCentralCoeff n * (1-ε) * (1-ε) +
    comparableCentralCoeff n * (1-ε)^2 * (2-ε)

/-- Uniform majorant for the sharp row factor, independent of the radial variables. -/
noncomputable def comparableCentralPrefactor (n : ℕ) : ℝ :=
  let τ := comparableAngleCap n
  Real.exp (4/(1-2*τ) - (1-48*(3*τ/(1-2*τ)))*comparableCentralQuadratic n)

theorem tendsto_comparableCentralTolerance : Tendsto comparableCentralTolerance atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private theorem log_sq_div_tendsto :
    Tendsto (fun n : ℕ ↦ (Real.log n)^2 / n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

/-- The chosen tolerance goes to zero slowly enough for the squared-deviation bound. -/
theorem tendsto_comparableCentralTolerance_mass :
    Tendsto (fun n : ℕ ↦ n * comparableCentralTolerance n ^ 2) atTop atTop := by
  have hg : Tendsto (fun n : ℕ ↦ (Real.log n)^2 / n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨log_sq_div_tendsto, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have h₁ := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
    exact div_pos (pow_pos h₁ _) (by positivity)
  apply (tendsto_inv_nhdsGT_zero.comp hg).congr'
  filter_upwards with n
  simp [comparableCentralTolerance, div_eq_mul_inv, mul_comm]

/-- The explicit exceptional angular bound vanishes for this tolerance. -/
theorem tendsto_comparableCentralAngleException :
    Tendsto (fun n : ℕ ↦ (3 + 88 / comparableCentralTolerance n ^ 2) / n) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).add (log_sq_div_tendsto.const_mul 88)
  simpa [comparableCentralTolerance, div_eq_mul_inv, add_mul, mul_assoc] using h

private theorem tendsto_comparableCentralCoeff : Tendsto comparableCentralCoeff atTop (𝓝 1) := by
  unfold comparableCentralCoeff
  simpa using
    ((tendsto_const_nhds (x := (1:ℝ))).sub tendsto_comparableCentralTolerance).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))

private theorem tendsto_comparableCentralQuadratic : Tendsto comparableCentralQuadratic atTop (𝓝 5) := by
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_comparableCentralTolerance
  have h2 := (tendsto_const_nhds (x := (2:ℝ))).sub tendsto_comparableCentralTolerance
  have h := (((tendsto_comparableCentralCoeff.mul h2).add ((tendsto_comparableCentralCoeff.mul h1).mul h1)).add
    ((tendsto_comparableCentralCoeff.mul (h1.pow 2)).mul h2))
  convert h using 1 <;> first | rfl | norm_num

private theorem tendsto_centralDenom :
    Tendsto (fun n : ℕ ↦ 1 - 2 * comparableAngleCap n) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_comparableAngleCap.const_mul 2)

private theorem tendsto_centralDelta :
    Tendsto (fun n : ℕ ↦ 3 * comparableAngleCap n / (1 - 2 * comparableAngleCap n)) atTop (𝓝 0) := by
  have h := (tendsto_comparableAngleCap.const_mul 3).div tendsto_centralDenom one_ne_zero
  change Tendsto (fun n : ℕ ↦ 3 * comparableAngleCap n / (1 - 2 * comparableAngleCap n)) atTop
    (𝓝 (3 * (0 : ℝ) / 1)) at h
  simpa using h

theorem tendsto_comparableCentralPrefactor :
    Tendsto comparableCentralPrefactor atTop (𝓝 (Real.exp (-1))) := by
  have hO := (tendsto_const_nhds (x := (4:ℝ))).div tendsto_centralDenom one_ne_zero
  have hQ := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_centralDelta.const_mul 48)
  have h := (hO.sub (hQ.mul tendsto_comparableCentralQuadratic)).rexp
  convert h using 1 <;> first | rfl | norm_num

/-- Uniform finite lower bound for the three moment coefficients when the omitted
fraction and the radial mixture weight are both at most the angular tolerance. -/
private theorem comparableCentralQuadratic_le {n m k : ℕ} {α : ℝ} (hn : 2 ≤ n) (hm : 0 < m)
    (hkm : m + k = n) (hε : comparableCentralTolerance n ≤ 1)
    (hB : 0 ≤ comparableCentralCoeff n) (hk : (k : ℝ) / n ≤ comparableCentralTolerance n)
    (hα : α ≤ comparableCentralTolerance n) :
    comparableCentralQuadratic n ≤ comparableSharpPenalty n m α (comparableCentralTolerance n) := by
  let ε := comparableCentralTolerance n
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hkm' : (m : ℝ) + k = n := by exact_mod_cast hkm
  have hsum : (m : ℝ) / n + k / (n : ℝ) = 1 := by rw [← add_div, hkm', div_self hN.ne']
  have hA : comparableCentralCoeff n ≤ ((m : ℝ) - 2) / n := by
    unfold comparableCentralCoeff; rw [sub_div]; linarith only [hk, hsum]
  have hC : comparableCentralCoeff n ≤ ((n : ℝ)-2)/m := calc
    _ ≤ ((n : ℝ)-2)/n := by
      have hε₀ : 0 ≤ comparableCentralTolerance n := inv_nonneg.mpr (Real.log_natCast_nonneg _)
      unfold comparableCentralCoeff; rw [sub_div, div_self hN.ne']; linarith
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hn))
      hM hmn
  have h₁ : 0 ≤ 1-ε := sub_nonneg.mpr hε
  have h₂ : 0 ≤ 2-ε := by dsimp only [ε]; linarith
  have h₃ : 1-ε ≤ 1-α := by dsimp only [ε]; linarith
  change comparableCentralCoeff n * (2-ε) + comparableCentralCoeff n * (1-ε) * (1-ε) +
    comparableCentralCoeff n * (1-ε)^2 * (2-ε) ≤ _
  unfold comparableSharpPenalty
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA h₂)
    (mul_le_mul_of_nonneg_right (mul_le_mul hA h₃ h₁ (hB.trans hA)) h₁))
    (mul_le_mul_of_nonneg_right (mul_le_mul hC (pow_le_pow_left₀ h₁ h₃ 2)
      (sq_nonneg _) (hB.trans hC)) h₂)

/-- One bound applies simultaneously to every central size and radial ratio. The
usual additional lower bound `log⁴ n ≤ k` is unnecessary for this upper bound. -/
theorem eventually_comparableSharpFactor_le_centralPrefactor :
    ∀ᶠ n : ℕ in atTop, ∀ (m k : ℕ) (α : ℝ), m + k = n → 0 < m →
      (k : ℝ) ≤ n / (Real.log n)^4 → α ≤ (k : ℝ) / n * Real.log n →
      comparableSharpFactor n m α (comparableCentralTolerance n) ≤ comparableCentralPrefactor n := by
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hd := (tendsto_centralDelta.const_mul 48).eventually_le_const (show (48:ℝ)*0 < 1 by norm_num)
  filter_upwards [ht, tendsto_comparableCentralCoeff.eventually_const_le (show (0:ℝ) < 1 by norm_num),
    hd, eventually_ge_atTop (2 : ℕ)] with n hlog hB hδ hn
  intro m k α hkm hm hk hα
  change 1 ≤ Real.log (n : ℝ) at hlog
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht' : 0 < Real.log (n:ℝ) := by linarith
  have hk' : (k : ℝ)/n ≤ 1 / (Real.log n)^4 := by
    apply (div_le_iff₀ hN).2; simpa [div_eq_mul_inv, mul_comm] using hk
  have hpow₂ : (Real.log n)^2 ≤ (Real.log n)^4 := pow_le_pow_right₀ hlog (by norm_num)
  have hpow₁ : Real.log n ≤ (Real.log n)^4 := by simpa using pow_le_pow_right₀ hlog (by norm_num : 1 ≤ 4)
  have hε : comparableCentralTolerance n ≤ 1 := by
    unfold comparableCentralTolerance; exact inv_le_one_of_one_le₀ hlog
  have hkk : (k : ℝ) / n ≤ comparableCentralTolerance n := hk'.trans (by
    simpa [comparableCentralTolerance, one_div] using one_div_le_one_div_of_le ht' hpow₁)
  have haa : α ≤ comparableCentralTolerance n := calc
    _ ≤ 1 / (Real.log n)^4 * Real.log n := hα.trans (mul_le_mul_of_nonneg_right hk' ht'.le)
    _ ≤ 1 / (Real.log n)^2 * Real.log n := mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (pow_pos ht' 2) hpow₂) ht'.le
    _ = _ := by unfold comparableCentralTolerance; field_simp
  exact Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (comparableCentralQuadratic_le hn hm hkm hε hB hkk haa) (sub_nonneg.mpr hδ)) _)

/-- The common numerical hypotheses of the row-product and angular-bulk bounds hold
on a single tail, for every central moved size at once. -/
theorem eventually_comparableCentralParameters :
    ∀ᶠ n : ℕ in atTop,
      0 < comparableCentralTolerance n ∧ comparableCentralTolerance n ≤ 1 ∧
      0 ≤ comparableAngleCap n ∧ 2 * comparableAngleCap n < 1 ∧
      48 * (3 * comparableAngleCap n / (1-2*comparableAngleCap n)) ≤ 1 ∧
      ∀ m k : ℕ, m + k = n → (k : ℝ) ≤ n / (Real.log n)^4 → 3 ≤ m ∧ n ≤ 2*m := by
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [ht, tendsto_centralDenom.eventually_const_lt (show (0:ℝ) < 1 by norm_num),
    (tendsto_centralDelta.const_mul 48).eventually_le_const (show (48:ℝ)*0 < 1 by norm_num),
    eventually_ge_atTop (6 : ℕ)] with n hlog hD hδ hn
  change 2 ≤ Real.log (n : ℝ) at hlog
  have hpos : 0 < Real.log (n : ℝ) := by linarith
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨inv_pos.mpr hpos, inv_le_one_of_one_le₀ (by linarith),
    div_nonneg (mul_nonneg (by norm_num) hpos.le) hN.le, by linarith, hδ, ?_⟩
  intro m k hkm hk
  have hpow : 2 ≤ (Real.log n)^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hlog 4
    norm_num at h
    linarith
  have hk' := hk.trans (div_le_div_of_nonneg_left hN.le (by norm_num : (0:ℝ) < 2) hpow)
  have hh : 2*k ≤ n := by exact_mod_cast (show 2*(k:ℝ) ≤ n by linarith)
  omega

end StableMatchingRefutation
