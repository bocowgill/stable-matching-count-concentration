module

public import StableMatchingRefutation.Marking
public import StableMatchingRefutation.SingleMark.Loss

/-! # Survival of one stable mark under the paper’s cap

Score and cycle arguments adapted from the private LennonPittel development at 74c5030b. -/

@[expose] public section
open Function Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped Topology BigOperators ENNReal
namespace StableMatchingRefutation
private theorem tendsto_smallRadius_div_scale :
    Tendsto (fun n : ℕ ↦ labelMass (@lowRadius n) / ((n : ℝ)*Real.log n)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hc
  have hN := hc.atTop_mul_atTop₀ hl
  have ht : Tendsto (fun n ↦ (pittelTinyMass n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp tendsto_pittelTinyMass_zero
  have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)/Real.log n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hl
  have hr := (hll.const_mul 4).sub (hl.const_div_atTop (Real.log 2))
  have hU := (ht.div_atTop hN).add ((hr.add (hN.const_div_atTop 2)).const_mul (Real.exp 3))
  simp only [mul_zero,sub_zero,add_zero] at hU
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
  · filter_upwards [hl.eventually_gt_atTop 0] with n h
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (mul_nonneg (Nat.cast_nonneg _) h.le)
  · filter_upwards [hl.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)] with n h hn
    have hr : 2 ≤ (Real.log n)^4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 4]
    have h0 : 0 < Real.log n := by linarith
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    refine (div_le_div_of_nonneg_right (lowRadius_mass_le hn hr) (mul_nonneg hn'.le h0.le)).trans_eq ?_
    rw [Real.log_div (pow_ne_zero _ h0.ne') (by norm_num),Real.log_pow]
    field_simp
    ring

/-- Under Pittel's first-moment law, a conditionally stable uniform mark
survives the exact score and short-cycle cap with probability tending to one. -/
theorem singleMark_survival_of_firstMoment
    (hP : Tendsto (fun n : ℕ ↦ expectedNumStableMatchings n / ((n:ℝ)*Real.log n))
      atTop (𝓝 ((Real.exp 1)⁻¹))) :
    Tendsto (fun n ↦ (markedStableLaw n).real (markIn (@retained n))) atTop (𝓝 1) := by
  classical
  let U := fun n : ℕ ↦ expectedNumStableMatchings n
  let N := fun n : ℕ ↦ (n:ℝ)*Real.log n
  let R := fun n ↦ labelMass (fun A : Matching n ↦ {x | A ∈ retained x})
  have hRm (n : ℕ) : R n / U n = (markedStableLaw n).real (markIn (@retained n)) := by
    rw [← retained_mean_eq_marked_probability]
    change _ = ∫ x, ((retained x).card : ℝ) / expectedNumStableMatchings n ∂continuousScoreLaw n
    rw [integral_div,
      integral_card_eq_sum_events _ _ (measurable_retained n)]
    rfl
  have hRle (n : ℕ) : R n ≤ U n := by
    rw [show U n = _ from (labelMass_stable n).symm]
    apply Finset.sum_le_sum
    intro A _
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_injective_rows n] with x hx hr
    have hstable := retained_subset x hr
    exact (isStable_profileOfScores_iff hx A).mp (Finset.mem_filter.mp hstable).2
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hc
  have hN : Tendsto N atTop atTop := hc.atTop_mul_atTop₀ hl
  have hb := (tendsto_smallRadius_div_scale.add (tendsto_largeShare_zero.div_atTop hN)).div hP
    (inv_ne_zero (Real.exp_pos 1).ne')
  have h7 : Tendsto (fun n : ℕ ↦ (n:ℝ)^7) atTop atTop := (tendsto_pow_atTop (by decide : 7 ≠ 0)).comp hc
  have hL := Real.tendsto_log_atTop.comp (hc.comp tendsto_cutoff_atTop)
  have herror := (hb.add (h7.const_div_atTop 8)).add (hL.const_div_atTop 20)
  simp only [add_zero,zero_div] at herror
  have loss : Tendsto (fun n ↦ 1 - R n/U n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herror
    · exact .of_forall fun n ↦ sub_nonneg.mpr ((div_le_one (mean_pos n)).mpr (hRle n))
    · filter_upwards [eventually_mean_le_retained_add_losses, hN.eventually_gt_atTop 0] with n he hscale
      have hm : 0 < U n := mean_pos n
      change U n ≤ R n + _ + _ + _ * U n at he
      change 1 - R n/U n ≤ (_ / N n + _ / N n)/(U n/N n) + _ + _
      rw [← add_div, div_div_div_cancel_right₀ hscale.ne']
      have he' : U n - R n ≤ labelMass (@lowRadius n) + labelMass (@largeShare n) +
          (8/(n:ℝ)^7 + 20/Real.log (cutoff n)) * U n := by linarith only [he]
      change 1 - R n/U n ≤ _ + 8/(n:ℝ)^7 + 20/Real.log (cutoff n)
      calc
        _ = (U n - R n)/U n := by rw [sub_div,div_self hm.ne']
        _ ≤ _ := div_le_div_of_nonneg_right he' hm.le
        _ = _ := by rw [add_div,mul_div_cancel_right₀ _ hm.ne']; ring
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub loss
  simp only [sub_zero, sub_sub_cancel] at h
  exact h.congr hRm

end StableMatchingRefutation
