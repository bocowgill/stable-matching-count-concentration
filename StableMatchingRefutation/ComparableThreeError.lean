module
public import StableMatchingRefutation.TwoMark.ComparableBetaTail
public import StableMatchingRefutation.TwoMark.BetaIntegral

/-! # Integrated sharp-row and exterior errors on the comparable beta law -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace StableMatchingRefutation

/-- The common radial majorant, after retaining one gap factor. -/
noncomputable def comparableRadialDensity (q x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (q*x) / x)

/-- Additive radial majorant: sharp rows plus angular failures, small weak total,
and large weak share. The last two regions need not be disjoint. -/
noncomputable def comparableThreeErrorEnvelope (n k t c C e q x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c + C*e) * comparableRadialDensity q x +
    (if x*q ≤ 1 then ENNReal.ofReal C * comparableRadialDensity q x else 0) +
    (if k*t < n*q then ENNReal.ofReal C * comparableRadialDensity q x else 0)

private theorem threeErrorInner {n k t c C e q : ℝ} (hn : 1 ≤ n) (hq : q ∈ Ioc 0 1) :
    (∫⁻ x in Ioc 0 n, comparableThreeErrorEnvelope n k t c C e q x) ≤
      (ENNReal.ofReal (c+C*e)*comparableDampedRadial n q + ENNReal.ofReal C) +
        (if k*t < n*q then ENNReal.ofReal C * ENNReal.ofReal (1+Real.log n) else 0) := by
  let D := comparableRadialDensity q
  have hD : Measurable D := by
    change Measurable (fun x : ℝ ↦ ENNReal.ofReal (min 1 (q*x)/x))
    fun_prop
  let g (x : ℝ) := ENNReal.ofReal (c+C*e)*D x
  let lo (x : ℝ) := if x*q ≤ 1 then ENNReal.ofReal C * D x else 0
  have hg : Measurable g := measurable_const.mul hD
  have hl : Measurable lo := Measurable.ite (measurableSet_le (measurable_id.mul_const q) measurable_const)
    (measurable_const.mul hD) measurable_const
  have hlow : (∫⁻ x in Ioc 0 n, lo x) ≤ ENNReal.ofReal C := by
    have he (x : ℝ) : lo x = (Iic q⁻¹).indicator (fun x ↦ ENNReal.ofReal C * D x) x := by
      have hh : x*q ≤ 1 ↔ x ≤ q⁻¹ := by rw [← one_div, le_div_iff₀ hq.1]
      by_cases h : x ≤ q⁻¹
      · simp only [lo, hh, ite_eq_left h, indicator_of_mem (show x ∈ Iic q⁻¹ from h)]
      · simp only [lo, hh, ite_eq_right h, indicator_of_notMem (show x ∉ Iic q⁻¹ from h)]
    simp_rw [he]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hs : Iic q⁻¹ ∩ Ioc (0 : ℝ) n ⊆ Ioc 0 q⁻¹ := fun _ h ↦ ⟨h.2.1,h.1⟩
    have hle : (∫⁻ x in Iic q⁻¹ ∩ Ioc 0 n, D x) ≤ 1 :=
      (lintegral_mono' (Measure.restrict_mono hs le_rfl) le_rfl).trans
        (comparableDampedRadial_inv_le_one hq.1)
    exact (mul_le_mul_right hle _).trans_eq (mul_one _)
  have hlog : comparableDampedRadial n q ≤ ENNReal.ofReal (1+Real.log n) :=
    (comparableDampedRadial_le (zero_le_one.trans hn) hq.1).trans (ENNReal.ofReal_le_ofReal
      (by gcongr; exact max_le (Real.log_le_log (mul_pos (zero_lt_one.trans_le hn) hq.1)
        (mul_le_of_le_one_right (zero_le_one.trans hn) hq.2)) (Real.log_nonneg hn)))
  change (∫⁻ x in Ioc 0 n, (g x + lo x) + _) ≤ _
  have hgl : Measurable (fun x ↦ g x + lo x) := hg.add hl
  rw [lintegral_add_left hgl, lintegral_add_left hg]
  have hmain : (∫⁻ x in Ioc 0 n, g x) = ENNReal.ofReal (c+C*e)*comparableDampedRadial n q :=
    lintegral_const_mul' _ D ENNReal.ofReal_ne_top
  rw [hmain]
  apply add_le_add (add_le_add_right hlow _)
  by_cases hbad : k*t < n*q
  · simp only [hbad, ite_true]
    exact (lintegral_const_mul' _ D ENNReal.ofReal_ne_top).le.trans (mul_le_mul_right hlog _)
  · simp [hbad]

/-- Combine the radial and angular losses for any dominated integrand. Here
`i+1` is the common count, `j+1` the moved count, `c` the sharp bulk coefficient,
`C` a coarse coefficient, and `e` a bound on the exceptional angular fraction. -/
theorem comparableThreeErrorIntegral_le (i j : ℕ) (t c C e : ℝ)
    (ht : 0 < t) (hc : 0 ≤ c) (hC : 0 ≤ C) (he : 0 ≤ e) (H : ℝ → ℝ → ℝ≥0∞)
    (hH : ∀ q ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ioc (0 : ℝ) ((i:ℝ)+j+2),
      H q x ≤ comparableThreeErrorEnvelope ((i:ℝ)+j+2) (i+1) t c C e q x) :
    (∫⁻ q in Ioc (0 : ℝ) 1, (∫⁻ x in Ioc (0 : ℝ) ((i:ℝ)+j+2), H q x) *
      ENNReal.ofReal (q^i*(1-q)^j)) ≤
    ENNReal.ofReal ((((i.factorial : ℝ)*j.factorial/(i+j+1).factorial)) *
      ((c+C*e)*(1+Real.log (1+((i:ℝ)+1))) +
        C*(1+(1+Real.log ((i:ℝ)+j+2))/t))) := by
  let n : ℝ := i+j+2
  let k : ℝ := i+1
  let B : ℝ := (i.factorial : ℝ)*j.factorial/(i+j+1).factorial
  let w (q : ℝ) := ENNReal.ofReal (q^i*(1-q)^j)
  let D (q : ℝ) := comparableDampedRadial n q
  let tail (q : ℝ) := if k*t < n*q then w q else 0
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hD : Measurable D := by
    have hF : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (min 1 (p.1*p.2) / p.2)) := by fun_prop
    exact hF.lintegral_prod_right' (ν := volume.restrict (Ioc 0 n))
  have hn : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hβ : (∫⁻ q in Ioc (0 : ℝ) 1, w q) = ENNReal.ofReal B := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have h := lintegral_pairBetaDensity (i+j+2) (i+1) (by omega) (by omega)
    simpa only [w,B,pairBetaDensity,pairSizeBetaFactor,Nat.add_one_sub_one,
      show i+j+2-(i+1)-1=j by omega, show i+j+2-1=i+j+1 by omega] using h
  have hmain : (∫⁻ q in Ioc (0 : ℝ) 1, D q * w q) ≤ ENNReal.ofReal ((1+Real.log (1+k))*B) :=
    comparableBetaDampedRadial_le i j
  have htail : (∫⁻ q in Ioc (0 : ℝ) 1, tail q) ≤ ENNReal.ofReal (B/t) :=
    comparableBetaShare_tail_le i j ht
  let a := ENNReal.ofReal (c+C*e)
  let b := ENNReal.ofReal C
  let d := ENNReal.ofReal (C*(1+Real.log n))
  have hlog : 0 ≤ 1+Real.log n := add_nonneg zero_le_one (Real.log_nonneg hn)
  have hce := add_nonneg hc (mul_nonneg hC he)
  calc
    _ ≤ ∫⁻ q in Ioc (0 : ℝ) 1, (a*(D q*w q)+b*w q)+d*tail q := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro q hq
      have hinner := (setLIntegral_mono' measurableSet_Ioc (hH q hq)).trans
        (threeErrorInner (n := n) (k := k) (t := t) hn hq)
      refine (mul_le_mul_left hinner (w q)).trans_eq ?_
      by_cases hz : k*t < n*q <;> simp [hz, tail, a, b, d, D, ENNReal.ofReal_mul hC, add_mul, mul_assoc]
    _ ≤ a*ENNReal.ofReal ((1+Real.log (1+k))*B)+b*ENNReal.ofReal B+d*ENNReal.ofReal (B/t) := by
      have hm : Measurable (fun q ↦ a*(D q*w q)) := measurable_const.mul (hD.mul hw)
      have hc' : Measurable (fun q ↦ b*w q) := measurable_const.mul hw
      have hmc : Measurable (fun q ↦ a*(D q*w q)+b*w q) := hm.add hc'
      rw [lintegral_add_left hmc, lintegral_add_left hm,
        lintegral_const_mul' a _ ENNReal.ofReal_ne_top, lintegral_const_mul' b _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' d _ ENNReal.ofReal_ne_top, hβ]
      exact add_le_add (add_le_add_left (mul_le_mul_right hmain a) _) (mul_le_mul_right htail d)
    _ = _ := by
      have hs : 0 ≤ 1 + Real.log (1+k) := by
        apply add_nonneg zero_le_one (Real.log_nonneg _)
        dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) i]
      dsimp only [a,b,d]
      rw [← ENNReal.ofReal_mul hce, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC hlog),
        ← ENNReal.ofReal_add (mul_nonneg hce (mul_nonneg hs hB)) (mul_nonneg hC hB),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hce (mul_nonneg hs hB)) (mul_nonneg hC hB))
          (mul_nonneg (mul_nonneg hC hlog) (div_nonneg hB ht.le))]
      congr 1
      dsimp [B,n,k]
      ring

end StableMatchingRefutation
