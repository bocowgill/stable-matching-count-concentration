module

public import StableMatchingRefutation.PairComparableSumDamping

/-! # Localizing the radial share with its first beta moment
For k common columns and m moved columns, the weak radial share ξ/(ξ+η)
has beta weight with parameters k,m. This statement is about the integrating
weight, not the distribution of angles conditional on stability. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace StableMatchingRefutation

/-- The bad beta share has at most a 1/t fraction of the angular weight. -/
theorem comparableBetaShare_tail_le (i j : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫⁻ q : ℝ in Ioc 0 1,
      (if (((i:ℝ)+1)*t < ((i:ℝ)+j+2)*q) then ENNReal.ofReal (q^i*(1-q)^j) else 0)) ≤
      ENNReal.ofReal (((i.factorial : ℝ)*j.factorial/(i+j+1).factorial)/t) := by
  let n : ℝ := i+j+2
  let k : ℝ := i+1
  let w (q : ℝ) := q^i*(1-q)^j
  let g (q : ℝ) := (n/(k*t))*(q*w q)
  have hn : 0 < n := by dsimp [n]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hg : Continuous g := by dsimp [g,w]; fun_prop
  have hw {q : ℝ} (hq : q ∈ Ioc 0 1) : 0 ≤ w q :=
    mul_nonneg (pow_nonneg hq.1.le _) (pow_nonneg (sub_nonneg.mpr hq.2) _)
  have hg₀ {q : ℝ} (hq : q ∈ Ioc 0 1) : 0 ≤ g q :=
    mul_nonneg (div_nonneg hn.le (mul_pos hk ht).le) (mul_nonneg hq.1.le (hw hq))
  calc
    _ ≤ ∫⁻ q : ℝ in Ioc 0 1, ENNReal.ofReal (g q) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro q hq
      split_ifs with h
      · apply ENNReal.ofReal_le_ofReal
        have hx : 1 ≤ n*q/(k*t) := (one_le_div (mul_pos hk ht)).2 (le_of_lt h)
        calc
          w q = 1*w q := (one_mul _).symm
          _ ≤ (n*q/(k*t))*w q := mul_le_mul_of_nonneg_right hx (hw hq)
          _ = g q := by dsimp [g]; ring
      · exact zero_le
    _ = ENNReal.ofReal (∫ q : ℝ in 0..1, g q) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      symm
      apply ofReal_integral_eq_lintegral_ofReal (hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      exact ae_restrict_of_forall_mem measurableSet_Ioc (fun _ hq ↦ hg₀ hq)
    _ = _ := by
      congr 1
      unfold g
      rw [intervalIntegral.integral_const_mul]
      have hm : n * (∫ q : ℝ in 0..1, q*w q) =
          k * ((i.factorial : ℝ)*j.factorial/(i+j+1).factorial) := by
        simpa only [n,k,w,comparableUnitBetaIntegral] using comparableBetaFirstMoment i j
      field_simp [ht.ne', hk.ne'] at hm ⊢; nlinarith

end StableMatchingRefutation
