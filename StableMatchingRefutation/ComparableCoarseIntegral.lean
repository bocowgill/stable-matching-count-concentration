module
public import StableMatchingRefutation.ComparableCoarseDensity
public import StableMatchingRefutation.TwoMark.BetaIntegral
import all StableMatchingRefutation.TwoMark.BetaIntegral
/-! # A uniform one-sided radial envelope, including zero common workers -/
@[expose] public section
open MeasureTheory Set StableMarriage
open scoped ENNReal
namespace StableMatchingRefutation

private theorem comparable_radial_beta {n k m : ℕ} (hk : 0 < k) (hkm : k < m)
    (b : ℝ → ℝ≥0∞) (hb : Measurable b)
    (hpoint : ∀ w y : ℝ, 0 < w → 0 < y → w + y ≤ n →
      ENNReal.ofReal (w^(n-1) * y^(k-1) * (pairLaplaceClosed (w+y)^n * pairLaplaceClosed w^k)) ≤
        b (w+y) * pairBetaDilation m k (w+y) y) :
    (∫⁻ w, ∫⁻ y, pairRadialUpperKernel n k 0 (w, y, 0) ∂spouseRadialLaw k ∂spouseRadialLaw n) ≤
      ENNReal.ofReal (((n-1).factorial : ℝ) * (k-1).factorial)⁻¹ *
        ((∫⁻ s in Ioc (0 : ℝ) n, b s) * ENNReal.ofReal (pairSizeBetaFactor m k)) := by
  let C := (((n-1).factorial : ℝ) * (k-1).factorial)⁻¹
  let B := (Ioc (0 : ℝ) n).indicator b
  let F (p : ℝ × ℝ) := B p.1 * pairBetaDilation m k p.1 p.2
  have hB : Measurable B := hb.indicator measurableSet_Ioc
  have hF : Measurable F := by
    dsimp [F, pairBetaDilation, Set.indicator, pairBetaDensity]
    apply (hB.comp measurable_fst).mul
    apply Measurable.ite (measurableSet_lt measurable_const measurable_snd |>.inter
      (measurableSet_lt measurable_snd measurable_fst)) _ measurable_const
    fun_prop
  let D (a : ℕ) (s : ℝ) := ENNReal.ofReal (s^(a-1) / ((a-1).factorial : ℝ))
  have hD (a : ℕ) : Measurable (D a) := by dsimp [D]; fun_prop
  let K (p : ℝ × ℝ) := pairRadialUpperKernel n k 0 (p.1,p.2,0)
  have hK : Measurable K := (measurable_pairRadialUpperKernel ..).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let R := (volume : Measure ℝ).restrict (Ioi 0)
  change (∫⁻ w, ∫⁻ y, K (w,y) ∂(R.withDensity (D k)) ∂(R.withDensity (D n))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hD n) hK.lintegral_prod_right']
  have hinner (w : ℝ) : D n w * (∫⁻ y, K (w,y) ∂(R.withDensity (D k))) =
      ∫⁻ y, D n w * (D k y * K (w,y)) ∂(R) := by
    have hw : Measurable (fun y ↦ K (w,y)) := hK.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ (hD k) hw]
    exact (lintegral_const_mul (D n w) ((hD k).mul hw)).symm
  change (∫⁻ w, D n w * (∫⁻ y, K (w,y) ∂(R.withDensity (D k))) ∂(R)) ≤ _
  simp_rw [hinner]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∫⁻ w in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal C * F (w+y,y) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro w hw
      apply setLIntegral_mono' measurableSet_Ioi
      intro y hy
      have hw' : 0 < w := hw
      have hy' : 0 < y := hy
      by_cases hcut : w + y ≤ n
      · have hpos : 0 < w + y := add_pos hw hy
        have hE : (w,y,0) ∈ pairAggregateCutoff n := by simpa [pairAggregateCutoff] using hcut
        have heq : K (w,y) = ENNReal.ofReal (pairLaplaceClosed (w+y)^n * pairLaplaceClosed w^k) := by
          simp [K, pairRadialUpperKernel, hE, pairAggregateLaplace, pairLaplaceClosed,
            pairLaplace_of_pos hw', pairLaplace_of_pos hpos]
        rw [heq]
        have hdw : 0 ≤ w^(n-1) / ((n-1).factorial : ℝ) := by positivity
        have hdy : 0 ≤ y^(k-1) / ((k-1).factorial : ℝ) := by positivity
        change ENNReal.ofReal _ * (ENNReal.ofReal _ * _) ≤ _
        rw [← ENNReal.ofReal_mul hdy, ← ENNReal.ofReal_mul hdw]
        simp only [F, B, indicator_of_mem (show w+y ∈ Ioc (0 : ℝ) n from ⟨hpos,hcut⟩)]
        refine le_trans (le_of_eq ?_) (mul_le_mul_right (hpoint w y hw hy hcut) (ENNReal.ofReal C))
        rw [← ENNReal.ofReal_mul hC]
        congr 1
        dsimp [C]
        ring
      · have hE : (w,y,0) ∉ pairAggregateCutoff n := by simpa [pairAggregateCutoff] using hcut
        simp [K, pairRadialUpperKernel, hE]
    _ ≤ ∫⁻ w : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal C * F (w+y,y) :=
      lintegral_mono' Measure.restrict_le_self fun w ↦ lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      let G (p : ℝ × ℝ) := ENNReal.ofReal C * F p
      have hG : Measurable G := measurable_const.mul hF
      have ht : (∫⁻ w : ℝ, ∫⁻ y : ℝ, G (w+y,y)) = ∫⁻ w : ℝ, ∫⁻ y : ℝ, G (w,y) := by
        rw [lintegral_lintegral_swap (f := fun w y : ℝ ↦ G (w+y,y)) (hG.comp
          ((measurable_fst.add measurable_snd).prodMk measurable_snd)).aemeasurable,
          lintegral_lintegral_swap (f := fun w y : ℝ ↦ G (w,y)) hG.aemeasurable]
        exact lintegral_congr fun y ↦ lintegral_add_right_eq_self (fun s : ℝ ↦ G (s,y)) y
      rw [ht]
      have heq (s : ℝ) : (∫⁻ y : ℝ, G (s,y)) =
          ENNReal.ofReal C * (B s * ENNReal.ofReal (pairSizeBetaFactor m k)) := by
        by_cases hs : s ∈ Ioc (0 : ℝ) n
        · simp only [G,F,← mul_assoc, lintegral_const_mul _ (measurable_pairBetaDilation ..),
            lintegral_pairBetaDilation hk hkm hs.1]
        · simp [G,F,B,indicator_of_notMem hs]
      simp_rw [heq]
      rw [lintegral_const_mul _ (hB.mul_const _), lintegral_mul_const _ hB,
        show (∫⁻ s, B s) = ∫⁻ s in Ioc (0 : ℝ) n, b s from lintegral_indicator measurableSet_Ioc _]

private theorem phi_pow_drop {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    pairLaplaceClosed x ^ n ≤ pairLaplaceClosed x * x⁻¹ ^ (n-1) := calc
  _ = pairLaplaceClosed x * pairLaplaceClosed x ^ (n-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  _ ≤ _ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pairLaplaceClosed_nonneg hx) (pairLaplaceClosed_le_inv hx) _)
    (pairLaplaceClosed_nonneg hx)

/-- Uniform coarse radial estimate for a positive number of common workers. -/
theorem comparable_radial_coarse_le {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (∫⁻ w, ∫⁻ y, pairRadialUpperKernel n k 0 (w, y, 0) ∂spouseRadialLaw k ∂spouseRadialLaw n) ≤
      ENNReal.ofReal (((n-1).factorial : ℝ) * (k-1).factorial)⁻¹ *
        (ENNReal.ofReal (1 + Real.log n) * ENNReal.ofReal (pairSizeBetaFactor n k)) := by
  refine (comparable_radial_beta hk hkn (fun s ↦ ENNReal.ofReal (pairLaplaceClosed s))
    measurable_pairLaplaceClosed.ennreal_ofReal ?_).trans ?_
  · intro w y hw hy _
    have ht : 0 < w+y := add_pos hw hy
    have hyD : y ∈ Ioo 0 (w+y) := ⟨hy, by linarith⟩
    rw [pairBetaDilation, indicator_of_mem hyD, ← ENNReal.ofReal_mul (pairLaplaceClosed_nonneg ht),
      scaled_pairBetaDensity_eq hk hkn ht, add_sub_cancel_right]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ w^(n-1) * y^(k-1) *
          ((pairLaplaceClosed (w+y) * (w+y)⁻¹^(n-1)) * w⁻¹^k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (phi_pow_drop ht (by omega))
          (pow_le_pow_left₀ (pairLaplaceClosed_nonneg hw) (pairLaplaceClosed_le_inv hw) _)
          (pow_nonneg (pairLaplaceClosed_nonneg hw) _) (mul_nonneg (pairLaplaceClosed_nonneg ht)
            (by positivity))
      _ = _ := by
        rw [show w^(n-1) = w^k*w^(n-k-1) by rw [← pow_add]; congr 1; omega]
        simp only [inv_pow]
        field_simp
  · gcongr
    exact lintegral_pairLaplaceClosed_le n (by omega)

/-- With no common worker the formal beta(n,0) envelope is invalid. Keep one gap
Laplace factor bounded by one instead; beta(n,1) cancels the radial length n. -/
theorem comparable_radial_coarse_endpoint_le {n : ℕ} (hn : 0 < n) :
    (∫⁻ w, ∫⁻ y, pairRadialUpperKernel n n 0 (w, y, 0) ∂spouseRadialLaw n ∂spouseRadialLaw n) ≤
      ENNReal.ofReal (((n-1).factorial : ℝ) * (n-1).factorial)⁻¹ := by
  refine (comparable_radial_beta hn (m := n+1) (by omega) (fun _ ↦ 1) measurable_const ?_).trans ?_
  · intro w y hw hy _
    have ht : 0 < w+y := add_pos hw hy
    have hyD : y ∈ Ioo 0 (w+y) := ⟨hy, by linarith⟩
    rw [one_mul, pairBetaDilation, indicator_of_mem hyD, scaled_pairBetaDensity_eq hn (by omega) ht,
      add_sub_cancel_right, Nat.add_one_sub_one, show n+1-n-1=0 by omega, pow_zero, mul_one]
    apply ENNReal.ofReal_le_ofReal
    have hgap : pairLaplaceClosed w^n ≤ w⁻¹^(n-1) :=
      (phi_pow_drop hw hn).trans (mul_le_of_le_one_left (by positivity) (pairLaplaceClosed_le_one hw))
    calc
      _ ≤ w^(n-1) * y^(n-1) * ((w+y)⁻¹^n * w⁻¹^(n-1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (pairLaplaceClosed_nonneg ht) (pairLaplaceClosed_le_inv ht) _)
          hgap (pow_nonneg (pairLaplaceClosed_nonneg hw) _) (by positivity)
      _ = _ := by simp only [inv_pow]; field_simp
  · have hfac : (n.factorial : ℝ) = n * (n-1).factorial := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [Nat.factorial_succ]
    have hB : pairSizeBetaFactor (n+1) n = (n : ℝ)⁻¹ := by
      simp [pairSizeBetaFactor, hfac]
      field_simp
    simp [hB, Real.volume_Ioc, ENNReal.ofReal_inv_of_pos (show 0 < (n : ℝ) by exact_mod_cast hn),
      ENNReal.mul_inv_cancel (show (n : ℝ≥0∞) ≠ 0 by exact_mod_cast hn.ne') (by simp)]

end StableMatchingRefutation
