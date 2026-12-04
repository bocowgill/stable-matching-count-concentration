module

public import StableMatchingRefutation.Marking
public import StableMatchingRefutation.SingleMark.Mass

/-! # Radial window and discarded-mass estimates for Pittel’s first moment

Score and cycle arguments adapted from the private LennonPittel development at 74c5030b. -/

@[expose] public section
open Function Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped Topology BigOperators ENNReal
namespace StableMatchingRefutation
theorem sum_measure_scoreStable_eq_expected (n : ℕ) :
    (∑ A : Matching n, continuousScoreLaw n {x | IsScoreStable x A}) =
      ENNReal.ofReal (expectedNumStableMatchings n) := by
  rw [← labelMass_stable, labelMass_eq_toReal, ENNReal.ofReal_toReal]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
/-- Knuth's integral in the existing independent uniform preference model. -/
theorem ofReal_expectedNumStableMatchings_eq_pittelDensity (n : ℕ) :
    ENNReal.ofReal (expectedNumStableMatchings n) =
      (n.factorial : ℝ≥0∞) * (∫⁻ y, pittelDensity n y) := by
  rw [← sum_measure_scoreStable_eq_expected]
  simpa only [mem_univ, and_true, Measure.restrict_univ] using
    (sum_measure_scoreStable_and_femaleSpouse_eq_pittelDensity
      (n := n) MeasurableSet.univ)

/-- Both windows start at six times the natural logarithm of the size. -/
noncomputable def pittelRadiusLower (n : ℕ) : ℝ := 6 * Real.log n

/-- This upper radius makes the entire typical angular region fit inside the cube. -/
noncomputable def pittelRadiusUpper (n : ℕ) : ℝ := n / (Real.log n) ^ 2

private theorem tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_two_le_pittelRadiusLower : ∀ᶠ n in atTop, 2 ≤ pittelRadiusLower n := by
  filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n hn
  unfold pittelRadiusLower
  linarith

theorem eventually_pittelRadiusLower_le_upper :
    ∀ᶠ n in atTop, pittelRadiusLower n ≤ pittelRadiusUpper n := by
  have h : Tendsto (fun n : ℕ ↦ 6 * (Real.log n)^3 / (n : ℝ)) atTop (𝓝 0) := by
    have h' := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)).const_mul 6
    simpa [Function.comp_def, mul_div_assoc] using h'
  filter_upwards [(tendsto_order.mp h).2 1 zero_lt_one, eventually_gt_atTop (1 : ℕ)]
    with n hn hn'
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn')
  have hb : 6 * (Real.log n) ^ 3 < (n : ℝ) := by
    simpa only [one_mul] using (div_lt_iff₀ hpos).mp hn
  unfold pittelRadiusLower pittelRadiusUpper
  apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
  calc
    6 * Real.log n * Real.log n ^ 2 = 6 * Real.log n ^ 3 := by ring
    _ ≤ (n : ℝ) := hb.le

theorem eventually_pittelRadiusUpper_le_size :
    ∀ᶠ n in atTop, pittelRadiusUpper n ≤ (n : ℝ) := by
  filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n hn
  unfold pittelRadiusUpper
  apply div_le_self (Nat.cast_nonneg _)
  nlinarith

private theorem tendsto_log_log_nat_ratio_zero :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop

theorem tendsto_log_pittelRadiusLower_ratio_zero :
    Tendsto (fun n : ℕ ↦ Real.log (pittelRadiusLower n) / Real.log n) atTop (𝓝 0) := by
  have hconst : Tendsto (fun n : ℕ ↦ Real.log 6 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have h := hconst.add tendsto_log_log_nat_ratio_zero
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn
  rw [pittelRadiusLower, Real.log_mul (by norm_num) hn.ne', add_div]

theorem tendsto_log_pittelWindowUpper_ratio_one :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / pittelRadiusLower n) / Real.log n)
      atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_pittelRadiusLower_ratio_zero
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
    with n hlog hn
  have hL : 0 < pittelRadiusLower n := mul_pos (by norm_num) hlog
  rw [Real.log_div (by exact_mod_cast hn.ne') hL.ne', sub_div, div_self hlog.ne']

theorem tendsto_log_pittelWindowLower_ratio_one :
    Tendsto (fun n : ℕ ↦ Real.log (pittelRadiusUpper n / pittelRadiusLower n) / Real.log n)
      atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_log_log_nat_ratio_zero.const_mul 2)).sub tendsto_log_pittelRadiusLower_ratio_zero
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
    with n hlog hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < pittelRadiusLower n := mul_pos (by norm_num) hlog
  have hU : 0 < pittelRadiusUpper n := div_pos hn' (sq_pos_of_pos hlog)
  rw [Real.log_div hU.ne' hL.ne', pittelRadiusUpper,
    Real.log_div hn'.ne' (pow_ne_zero _ hlog.ne'), Real.log_pow, sub_div, sub_div,
    div_self hlog.ne', mul_div_assoc]
  norm_num

/-- A logarithmic window measured using its nonnegative `1 / s` density. -/
theorem lintegral_Ioc_inv_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ s in Ioc a b, ENNReal.ofReal s⁻¹) = ENNReal.ofReal (Real.log (b / a)) := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume a b :=
    (continuousOn_id.inv₀ fun _ hs ↦
      (ha.trans_le ((uIcc_of_le hab ▸ hs).1)).ne').intervalIntegrable
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi),
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using
    inv_nonneg.mpr (ha.trans hs.1).le

private theorem tendsto_log_pittelRadiusLower_half_ratio_zero :
    Tendsto (fun n : ℕ ↦ Real.log (pittelRadiusLower n / 2) / Real.log n) atTop (𝓝 0) := by
  have hconst : Tendsto (fun n : ℕ ↦ Real.log 2 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have h := tendsto_log_pittelRadiusLower_ratio_zero.sub hconst
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_two_le_pittelRadiusLower] with n hn
  rw [Real.log_div (by linarith : pittelRadiusLower n ≠ 0) (by norm_num), sub_div]

private theorem tendsto_pittelNormalizer_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log n) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_log_nat_atTop

private theorem tendsto_pittelSmallMass_bound_ratio_zero :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (Real.exp 3 * ((n : ℝ) * Real.log (pittelRadiusLower n / 2) + 2)) /
        ENNReal.ofReal ((n : ℝ) * Real.log n)) atTop (𝓝 0) := by
  have hconst : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) * Real.log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_pittelNormalizer_atTop
  have h := (tendsto_log_pittelRadiusLower_half_ratio_zero.add hconst).const_mul (Real.exp 3)
  simp only [add_zero, mul_zero] at h
  have h' := ENNReal.tendsto_ofReal h
  simp only [ENNReal.ofReal_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [← ENNReal.ofReal_div_of_pos (mul_pos hn' hlog)]
  congr 1
  field_simp

/-- The scores below the logarithmic window contribute a vanishing fraction of
the `n log n` scale. -/
theorem tendsto_pittelSmallMass_ratio_zero :
    Tendsto (fun n : ℕ ↦ (n.factorial : ℝ≥0∞) *
      (∫⁻ y in {y | spouseVectorTotal y ≤ pittelRadiusLower n}, pittelDensity n y) /
        ENNReal.ofReal ((n : ℝ) * Real.log n)) atTop (𝓝 0) := by
  have h := tendsto_pittelTinyMass_zero.add tendsto_pittelSmallMass_bound_ratio_zero
  simp only [zero_add] at h
  refine tendsto_const_nhds.squeeze' h (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_two_le_pittelRadiusLower,
    tendsto_pittelNormalizer_atTop.eventually_ge_atTop 1] with n hn hL hnorm
  have hd : 1 ≤ ENNReal.ofReal ((n : ℝ) * Real.log n) := by
    simpa using ENNReal.ofReal_le_ofReal hnorm
  refine (ENNReal.div_le_div_right (pittelSmallMass_le hn hL) _).trans ?_
  rw [ENNReal.add_div]
  gcongr
  calc
    _ ≤ pittelTinyMass n / 1 := ENNReal.div_le_div_left hd _
    _ = _ := div_one _
end StableMatchingRefutation
