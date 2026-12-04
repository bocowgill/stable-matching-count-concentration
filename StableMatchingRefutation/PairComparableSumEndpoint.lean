module

public import StableMatchingRefutation.PairComparableSumBeta

/-! # All-moved comparable pairs: the size-zero endpoint

For `μ = n` one retained damping factor provides the missing inverse angular factor.
Consequently the entire radial-angular majorant (5.1.6) is at most one.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace StableMatchingRefutation

/-- The beta-prime mass estimate on the entire positive half-line (not only
on finite angular windows). -/
theorem comparableBetaPrime_Ioi_le (m j : ℕ) :
    (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (u^m / (1+u)^(m+j+2))) ≤
      ENNReal.ofReal ((m.factorial : ℝ)*j.factorial/(m+j+1).factorial) := by
  have hU : (⋃ l : ℕ, Ioc (0 : ℝ) (l : ℝ)) = Ioi 0 :=
    iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ ↦ exists_nat_ge x
  rw [← hU, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun i j hij ↦
    Ioc_subset_Ioc_right (Nat.cast_le.mpr hij))]
  apply iSup_le
  intro l
  have hcont : ContinuousOn (fun u : ℝ ↦ u^m / (1+u)^(m+j+2)) (Icc 0 l) :=
    (continuous_id.pow m).continuousOn.div ((continuous_const.add continuous_id).pow
      (m+j+2)).continuousOn (fun u hu ↦ by have := hu.1; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by have := hu.1; positivity),
    ← intervalIntegral.integral_of_le (Nat.cast_nonneg l)]
  exact ENNReal.ofReal_le_ofReal (comparableBetaPrimeInterval_le m j le_rfl (Nat.cast_nonneg l))

private theorem comparableDampedEndpoint {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (m : ℕ) :
    (1-Real.exp (-x))/x * (1-Real.exp (-(x/(1+u))))^(m+1) * (u^m / (1+u)^(m+1)) ≤
      u^m / (1+u)^(m+2) := by
  have ht : 0 < 1+u := by linarith
  let p := 1-Real.exp (-(x/(1+u)))
  have hp : 0 ≤ p := by
    dsimp [p]; rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; positivity
  have hp1 : p ≤ 1 := by dsimp [p]; linarith [Real.exp_pos (-(x/(1+u)))]
  have hpt : p ≤ x/(1+u) := by dsimp [p]; linarith [Real.add_one_le_exp (-(x/(1+u)))]
  have hpow : p^(m+1) ≤ x/(1+u) := by
    rw [pow_succ]
    exact ((mul_le_mul_of_nonneg_right (pow_le_one₀ hp hp1) hp).trans_eq (one_mul p)).trans hpt
  have hphi : (1-Real.exp (-x))/x ≤ 1/x :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-x)]) hx.le
  have hmul := mul_le_mul hphi hpow (pow_nonneg hp _) (by positivity)
  refine (mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ u^m / (1+u)^(m+1))).trans_eq ?_
  rw [show m+2 = (m+1)+1 by omega, pow_succ (1+u) (m+1)]
  field_simp

/-- The entire `μ = n` endpoint integral (5.1.6) is at most one for `n = m+1`.
The estimate is therefore negligible after division by `(log n)²`, even without
the more delicate two-region split used in Section 5.1. -/
theorem comparableAllMovedIntegral_le_one (m : ℕ) :
    (∫⁻ x : ℝ in Ioc 0 ((m : ℝ)+1), ∫⁻ u : ℝ in Ioi 0,
      ENNReal.ofReal ((1-Real.exp (-x))/x * (1-Real.exp (-(x/(1+u))))^(m+1) *
        (u^m/(1+u)^(m+1)))) ≤ 1 := by
  have hr : (m.factorial : ℝ) * (Nat.factorial 0 : ℝ) / (m+0+1).factorial =
      ((m : ℝ)+1)⁻¹ := by
    simp [Nat.factorial_succ, field]
  calc
    _ ≤ ∫⁻ x : ℝ in Ioc 0 ((m : ℝ)+1), ENNReal.ofReal (((m : ℝ)+1)⁻¹) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      calc
        _ ≤ ∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (u^m/(1+u)^(m+2)) :=
          setLIntegral_mono' measurableSet_Ioi fun u hu ↦
            ENNReal.ofReal_le_ofReal (comparableDampedEndpoint hx.1 hu.le m)
        _ ≤ _ := by simpa only [hr, Nat.add_zero] using comparableBetaPrime_Ioi_le m 0
    _ = _ := by
      simp only [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul
        (by positivity : 0 ≤ ((m : ℝ)+1)⁻¹)]
      simp [show (m : ℝ)+1 ≠ 0 by positivity]

end StableMatchingRefutation
