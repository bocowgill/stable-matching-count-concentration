module

public import StableMatchingRefutation.SingleMark.PittelSimplexMoments
public import StableMatchingRefutation.SingleMark.Cells
public import StableMatchingRefutation.SingleMark.PittelRowApprox

/-! # A uniform two-dimensional row estimate

An integrated upper Taylor bound for the comparable-pair row product in Craig Lennon's
*On the Likely Number of Stable Marriages*, §5.2, (5.2.9)–(5.2.11).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators
namespace StableMatchingRefutation
noncomputable section

/-- Lebesgue measure on the open positive quadrant of the two scaled row variables. -/
def comparableQuadrant : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))

private theorem ae_quadrant : ∀ᵐ z ∂comparableQuadrant, 0 < z.1 ∧ 0 < z.2 := by
  unfold comparableQuadrant
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

private def monoWeight (k l : ℕ) (z : ℝ × ℝ) : ℝ :=
  (Real.exp (-z.1) * z.1 ^ k) * (Real.exp (-z.2) * z.2 ^ l)

private theorem integrable_exp_mono (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t^k) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent (show 0 < (k : ℝ) + 1 by positivity)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [add_sub_cancel_right, Real.rpow_natCast]

private theorem integral_exp_mono (k : ℕ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-t) * t^k) = (k.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  simp only [add_sub_cancel_right, Real.rpow_natCast]

private theorem integrable_monoWeight (k l : ℕ) : Integrable (monoWeight k l) comparableQuadrant :=
  (integrable_exp_mono k).mul_prod (integrable_exp_mono l)

private theorem integral_monoWeight (k l : ℕ) :
    (∫ z, monoWeight k l z ∂comparableQuadrant) = (k.factorial : ℝ) * l.factorial := by
  unfold monoWeight comparableQuadrant
  rw [integral_prod_mul (fun t : ℝ ↦ Real.exp (-t) * t^k) (fun s : ℝ ↦ Real.exp (-s) * s^l),
    integral_exp_mono, integral_exp_mono]

private theorem exp_neg_quadratic_upper (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f (x : ℝ) := 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt f (-1 + x + Real.exp (-x)) x := by
    have h₁ := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h₂ := (hasDerivAt_pow 2 x).div_const 2
    have h₃ := (hasDerivAt_id x).neg.exp
    apply ((h₁.add h₂).sub h₃).congr_deriv
    simp [id]
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x ↦
    show 0 ≤ -1 + x + Real.exp (-x) by linarith [Real.one_sub_le_exp_neg x])
  have h : f 0 ≤ f u := hm hu
  simpa [f, sub_nonneg] using h

private theorem cell_quadratic_upper (u : ℝ) (hu : 0 ≤ u) :
    1 - u ≤ Real.exp (-u - u ^ 2 / 2) := by
  let f (x : ℝ) := (1 - x) * Real.exp (x + x ^ 2 / 2)
  have hd (x : ℝ) : HasDerivAt f (-(x ^ 2) * Real.exp (x + x ^ 2 / 2)) x := by
    have h₁ := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h₂ := ((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).exp
    apply (h₁.mul h₂).congr_deriv
    simp [id]
    ring
  have hanti := antitone_of_hasDerivAt_nonpos hd (fun x ↦
    show -(x ^ 2) * Real.exp (x + x ^ 2 / 2) ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (Real.exp_nonneg _))
  have hh : f u ≤ f 0 := hanti hu
  rw [show -u - u ^ 2 / 2 = -(u + u ^ 2 / 2) by ring, Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (Real.exp_pos _)).2 (by simpa [f] using hh)

private def rowPolynomial (A B C : ℝ) (z : ℝ × ℝ) : ℝ :=
  monoWeight 0 0 z - (A / 2) * monoWeight 2 0 z - B * monoWeight 1 1 z -
    (C / 2) * monoWeight 0 2 z + (A + B + C)^2 * (monoWeight 4 0 z + monoWeight 0 4 z)

private theorem integrable_rowPolynomial (A B C : ℝ) :
    Integrable (rowPolynomial A B C) comparableQuadrant :=
  ((((integrable_monoWeight 0 0).sub ((integrable_monoWeight 2 0).const_mul _)).sub
    ((integrable_monoWeight 1 1).const_mul _)).sub ((integrable_monoWeight 0 2).const_mul _)).add
      (((integrable_monoWeight 4 0).add (integrable_monoWeight 0 4)).const_mul _)

private theorem integral_rowPolynomial (A B C : ℝ) :
    (∫ z, rowPolynomial A B C z ∂comparableQuadrant) =
      1 - (A + B + C) + 48 * (A + B + C)^2 := by
  unfold rowPolynomial
  repeat' first
    | rw [integral_add]
    | rw [integral_sub]
    | rw [integral_const_mul]
    | apply Integrable.add
    | apply Integrable.neg
    | apply Integrable.const_mul
    | apply integrable_monoWeight
  norm_num [integral_monoWeight, Nat.factorial]
  ring

private theorem quadratic_envelope {A B C t s : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Real.exp (-t - s - (A * t^2 / 2 + B*t*s + C*s^2 / 2)) ≤ rowPolynomial A B C (t,s) := by
  let q := A * t^2 / 2 + B*t*s + C*s^2 / 2
  let Q := A+B+C
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hmid : q ≤ Q * (t^2 + s^2) := by
    dsimp [q,Q]
    nlinarith [mul_nonneg hB (sq_nonneg (t-s)), mul_nonneg hA (sq_nonneg s),
      mul_nonneg hC (sq_nonneg t), mul_nonneg hA (sq_nonneg t), mul_nonneg hC (sq_nonneg s)]
  have hquad : q^2 / 2 ≤ Q^2 * (t^4 + s^4) := by
    have hl := mul_self_le_mul_self hq hmid
    nlinarith [mul_nonneg (sq_nonneg Q) (sq_nonneg (t^2-s^2))]
  have h := (exp_neg_quadratic_upper q hq).trans (add_le_add_right hquad (1-q))
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (Real.exp_nonneg (-t)) (Real.exp_nonneg (-s)))
  rw [show -t-s-(A*t^2/2+B*t*s+C*s^2/2) = -t + -s + -q by ring,
    Real.exp_add, Real.exp_add]
  apply hh.trans_eq
  unfold rowPolynomial monoWeight q Q
  simp only [pow_zero, pow_one, mul_one]
  ring

/-- The second-order penalty for two normalized lists of column rates. -/
def comparableRowPenalty {ι : Type*} (I : Finset ι) (u v : ι → ℝ) : ℝ :=
  (∑ j ∈ I, u j ^ 2) + (∑ j ∈ I, u j * v j) + ∑ j ∈ I, v j ^ 2

private theorem row_product_upper {ι : Type*} (I : Finset ι) (u v : ι → ℝ)
    (hu : ∀ j ∈ I, 0 ≤ u j) (hv : ∀ j ∈ I, 0 ≤ v j)
    (hu1 : ∑ j ∈ I, u j = 1) (hv1 : ∑ j ∈ I, v j = 1) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hcell : ∀ j ∈ I, t * u j + s * v j ≤ 1) :
    (∏ j ∈ I, (1 - (t * u j + s * v j))) ≤
      rowPolynomial (∑ j ∈ I, u j ^ 2) (∑ j ∈ I, u j * v j) (∑ j ∈ I, v j ^ 2) (t, s) := by
  have hsum : (∑ j ∈ I, (t * u j + s * v j)) = t + s := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu1, hv1]
  have hquad : (∑ j ∈ I, (t * u j + s * v j)^2) =
      t^2 * (∑ j ∈ I, u j ^ 2) + (2*t*s) * (∑ j ∈ I, u j * v j) + s^2 * ∑ j ∈ I, v j ^ 2 := by
    simp_rw [show ∀ j, (t*u j+s*v j)^2 = t^2 * u j ^ 2 + (2*t*s) * (u j*v j) +
      s^2 * v j ^ 2 from fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp := Finset.prod_le_prod₀ (s := I) (fun j hj ↦ sub_nonneg.mpr (hcell j hj))
    (fun j hj ↦ cell_quadratic_upper _ (add_nonneg (mul_nonneg ht (hu j hj)) (mul_nonneg hs (hv j hj))))
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    hsum, hquad] at hp
  refine hp.trans (le_trans (le_of_eq (congrArg Real.exp ?_))
    (quadratic_envelope (Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j))
      (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hu j hj) (hv j hj))
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j)) ht hs))
  ring

/-- Exact no-block product on any allowed normalized worker domain. The error is quadratic
in the row penalty, with an absolute constant independent of the labels and the dimension. -/
theorem integral_comparableRow_le {ι : Type*} (I : Finset ι) (u v : ι → ℝ)
    (hu : ∀ j ∈ I, 0 ≤ u j) (hv : ∀ j ∈ I, 0 ≤ v j)
    (hu1 : ∑ j ∈ I, u j = 1) (hv1 : ∑ j ∈ I, v j = 1)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hcell : ∀ z ∈ D, ∀ j ∈ I, z.1 * u j + z.2 * v j ≤ 1) :
    (∫ z in D, (∏ j ∈ I, (1 - (z.1 * u j + z.2 * v j))) ∂comparableQuadrant) ≤
      Real.exp (-(comparableRowPenalty I u v) + 48 * (comparableRowPenalty I u v)^2) := by
  let A := ∑ j ∈ I, u j ^ 2
  let B := ∑ j ∈ I, u j * v j
  let C := ∑ j ∈ I, v j ^ 2
  have hp : ∀ᵐ z ∂comparableQuadrant, 0 ≤ rowPolynomial A B C z := by
    filter_upwards [ae_quadrant] with z hz
    exact (Real.exp_pos _).le.trans (quadratic_envelope (Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j))
      (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hu j hj) (hv j hj))
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j)) hz.1.le hz.2.le)
  rw [← integral_indicator hD]
  refine (integral_mono_of_nonneg ?_ (integrable_rowPolynomial A B C) ?_).trans ?_
  · exact Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ D
      · simp only [indicator_of_mem hz, Pi.zero_apply]
        exact Finset.prod_nonneg (fun j hj ↦ sub_nonneg.mpr (hcell z hz j hj))
      · simp [indicator_of_notMem hz]
  · filter_upwards [ae_quadrant, hp] with z hz hpos
    by_cases h : z ∈ D
    · rw [indicator_of_mem h]
      exact row_product_upper I u v hu hv hu1 hv1 hz.1.le hz.2.le (hcell z h)
    · simpa [indicator_of_notMem h] using hpos
  · rw [integral_rowPolynomial]
    rw [show A + B + C = comparableRowPenalty I u v from rfl]
    linarith [Real.add_one_le_exp (-(comparableRowPenalty I u v) + 48 * (comparableRowPenalty I u v)^2)]

/-- A common upper bound on normalized column rates controls the row's quadratic penalty. -/
theorem comparableRowPenalty_le {ι : Type*} (I : Finset ι) (u v : ι → ℝ)
    (hu : ∀ j ∈ I, 0 ≤ u j) (hv : ∀ j ∈ I, 0 ≤ v j)
    (hu1 : ∑ j ∈ I, u j = 1) (hv1 : ∑ j ∈ I, v j = 1)
    {r : ℝ} (hu' : ∀ j ∈ I, u j ≤ r) (hv' : ∀ j ∈ I, v j ≤ r) :
    comparableRowPenalty I u v ≤ 3 * r := by
  have h (f g : ι → ℝ) (hf : ∀ j ∈ I, 0 ≤ f j) (hg : ∀ j ∈ I, g j ≤ r)
      (hs : ∑ j ∈ I, f j = 1) : (∑ j ∈ I, f j * g j) ≤ r := by
    calc
      _ ≤ ∑ j ∈ I, f j * r := Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hg j hj) (hf j hj)
      _ = r := by rw [← Finset.sum_mul, hs, one_mul]
  unfold comparableRowPenalty
  simp only [sq]
  linarith [h u u hu hu' hu1, h u v hu hv' hu1, h v v hv hv' hv1]

/-- Multiplying the row estimates costs at most exp(432 · number of rows · r²) in the
leading exponential bound when all normalized coordinate rates are bounded by r. -/
theorem comparableRow_product_le {κ : Type*} (J : Finset κ) (R Q : κ → ℝ) {r : ℝ}
    (hR : ∀ i ∈ J, 0 ≤ R i) (hQ : ∀ i ∈ J, 0 ≤ Q i)
    (hQr : ∀ i ∈ J, Q i ≤ 3*r) (hrow : ∀ i ∈ J, R i ≤ Real.exp (-(Q i) + 48*(Q i)^2)) :
    (∏ i ∈ J, R i) ≤ Real.exp (-(∑ i ∈ J, Q i) + 432 * J.card * r^2) := by
  apply (Finset.prod_le_prod₀ hR hrow).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  apply add_le_add_right
  calc
    _ ≤ ∑ _ ∈ J, (432 * r^2) := Finset.sum_le_sum fun i hi ↦ by
      nlinarith [mul_self_le_mul_self (hQ i hi) (hQr i hi)]
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem map_positiveRay_mul {r : ℝ} (hr : 0 < r) :
    (volume.restrict (Ioi (0 : ℝ))).map (r * ·) =
      ENNReal.ofReal r⁻¹ • (volume.restrict (Ioi (0 : ℝ))) := by
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) (measurable_const_mul r)
    (measurableSet_Ioi (a := (0 : ℝ)))
  have heq : (fun x : ℝ ↦ r*x) ⁻¹' Ioi 0 = Ioi 0 := by
    ext x
    exact mul_pos_iff_of_pos_left hr
  rw [heq, Real.map_volume_mul_left hr.ne', abs_of_pos (inv_pos.mpr hr),
    Measure.restrict_smul] at h
  exact h.symm

/-- Diagonal scaling of the two integrated row variables has the exact reciprocal-rate
Jacobian; no assumption on a triangle, box or integrand is needed. -/
theorem map_comparableQuadrant_scale {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    comparableQuadrant.map (Prod.map (S * ·) (T * ·)) =
      ENNReal.ofReal (S*T)⁻¹ • comparableQuadrant := by
  unfold comparableQuadrant
  rw [← Measure.map_prod_map _ _ (measurable_const_mul S) (measurable_const_mul T),
    map_positiveRay_mul hS, map_positiveRay_mul hT, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hS.le),
    mul_inv]

/-- The raw (unscaled) row integral has one factor of the inverse product of the actual
retained row rates, including both matched-column omissions. -/
theorem integral_comparableRow_raw_le {ι : Type*} (I : Finset ι) (U V : ι → ℝ)
    (hU : ∀ j ∈ I, 0 ≤ U j) (hV : ∀ j ∈ I, 0 ≤ V j) {S T : ℝ}
    (hSu : ∑ j ∈ I, U j = S) (hTv : ∑ j ∈ I, V j = T) (hS : 0 < S) (hT : 0 < T)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hcell : ∀ z ∈ D, ∀ j ∈ I, z.1 * U j + z.2 * V j ≤ 1) :
    (∫ z in D, (∏ j ∈ I, (1 - (z.1 * U j + z.2 * V j))) ∂comparableQuadrant) ≤
      (S*T)⁻¹ * Real.exp (-(comparableRowPenalty I (fun j ↦ U j / S) (fun j ↦ V j / T)) +
        48 * (comparableRowPenalty I (fun j ↦ U j / S) (fun j ↦ V j / T))^2) := by
  let u (j : ι) := U j / S
  let v (j : ι) := V j / T
  let E := (fun z : ℝ × ℝ ↦ (z.1/S, z.2/T)) ⁻¹' D
  have hE : MeasurableSet E := hD.preimage (by fun_prop)
  have hcell' (z : ℝ × ℝ) (hz : z ∈ E) (j : ι) (hj : j ∈ I) :
      z.1*u j + z.2*v j ≤ 1 := by
    convert hcell _ hz j hj using 1
    dsimp [u,v]
    ring
  have hb := integral_comparableRow_le I u v (fun j hj ↦ div_nonneg (hU j hj) hS.le)
    (fun j hj ↦ div_nonneg (hV j hj) hT.le)
    (by simp [u, ← Finset.sum_div, hSu, hS.ne']) (by simp [v, ← Finset.sum_div, hTv, hT.ne'])
    hE hcell'
  let f := E.indicator fun z : ℝ × ℝ ↦ ∏ j ∈ I, (1 - (z.1 * u j + z.2 * v j))
  have hf : Measurable f := Measurable.indicator (by fun_prop) hE
  have hmap := integral_map (μ := comparableQuadrant)
    ((measurable_const_mul S).prodMap (measurable_const_mul T)).aemeasurable hf.aestronglyMeasurable
  rw [map_comparableQuadrant_scale hS hT, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at hmap
  have heq (z : ℝ × ℝ) :
      f (Prod.map (S * ·) (T * ·) z) =
        D.indicator (fun p : ℝ × ℝ ↦ ∏ j ∈ I, (1 - (p.1 * U j + p.2 * V j))) z := by
    have hz : Prod.map (S * ·) (T * ·) z ∈ E ↔ z ∈ D := by
      simp [E, Prod.map, mul_div_cancel_left₀, hS.ne', hT.ne']
    by_cases hd : z ∈ D
    · simp only [f, indicator_of_mem (hz.mpr hd), indicator_of_mem hd, Prod.map_fst, Prod.map_snd]
      apply Finset.prod_congr rfl
      intro j _
      dsimp [u,v]
      field_simp
    · simp [f, indicator_of_notMem hd, indicator_of_notMem (mt hz.mp hd)]
  simp_rw [heq] at hmap
  rw [integral_indicator hD] at hmap
  rw [← hmap]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [f, integral_indicator hE] using hb

/-- The smaller worker score and the gap lie in a unit right triangle. -/
def comparableGapTriangle : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

theorem measurableSet_comparableGapTriangle : MeasurableSet comparableGapTriangle :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

/-- The unit-Jacobian shear sends the gap triangle to the ordered independent worker scores. -/
theorem map_comparableGapTriangle :
    (comparableQuadrant.restrict comparableGapTriangle).map (fun z ↦ (z.1, z.1 + z.2)) =
      unitScorePairLaw.restrict {z | z.1 < z.2} := by
  let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let S := {z : ℝ × ℝ | z.1 < z.2} ∩ (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 1)
  have hS : MeasurableSet S := (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_Ioc.prod measurableSet_Ioc)
  have hus : unitScoreLaw = volume.restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have hur : unitScorePairLaw.restrict {z | z.1 < z.2} = ν.restrict S := by
    rw [unitScorePairLaw, hus, Measure.prod_restrict, Measure.restrict_restrict
      (measurableSet_lt measurable_fst measurable_snd)]
  have heq : (fun z : ℝ × ℝ ↦ (z.1, z.1 + z.2)) ⁻¹' S =
      comparableGapTriangle ∩ (Ioi (0 : ℝ) ×ˢ Ioi 0) := by
    ext z
    change (z.1 < z.1 + z.2 ∧ (0 < z.1 ∧ z.1 ≤ 1) ∧ 0 < z.1 + z.2 ∧ z.1 + z.2 ≤ 1) ↔
      (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) ∧ 0 < z.1 ∧ 0 < z.2
    constructor
    · rintro ⟨h, hx, hy⟩
      refine ⟨⟨hx.1.le, by linarith, hy.2⟩, hx.1, by linarith⟩
    · rintro ⟨h, hx, hy⟩
      exact ⟨by linarith, ⟨hx, by linarith [h.2.2]⟩, by linarith, h.2.2⟩
  have hg : Measurable (fun z : ℝ × ℝ ↦ (z.1, z.1 + z.2)) := by fun_prop
  have h := Measure.restrict_map (μ := ν) hg hS
  rw [heq, (measurePreserving_prod_add (volume : Measure ℝ) volume).map_eq] at h
  rw [hur, comparableQuadrant, Measure.prod_restrict,
    Measure.restrict_restrict measurableSet_comparableGapTriangle]
  exact h.symm

/-- Raw row bound stated directly for the independent ordered pair of worker spouse scores.
The common-score case uses a single coordinate instead. -/
theorem integral_comparableRow_unitScores_le {ι : Type*} (I : Finset ι) (U V : ι → ℝ)
    (hU : ∀ j ∈ I, U j ∈ Icc (0 : ℝ) 1) (hV : ∀ j ∈ I, V j ∈ Icc (0 : ℝ) 1)
    {S T : ℝ} (hSu : ∑ j ∈ I, U j = S) (hTv : ∑ j ∈ I, V j = T)
    (hS : 0 < S) (hT : 0 < T) :
    (∫ z in {z : ℝ × ℝ | z.1 < z.2},
      (∏ j ∈ I, (1 - (z.1 * U j + (z.2 - z.1) * V j))) ∂unitScorePairLaw) ≤
      (S*T)⁻¹ * Real.exp (-(comparableRowPenalty I (fun j ↦ U j / S) (fun j ↦ V j / T)) +
        48 * (comparableRowPenalty I (fun j ↦ U j / S) (fun j ↦ V j / T))^2) := by
  have hg : Measurable (fun z : ℝ × ℝ ↦ (z.1, z.1 + z.2)) := by fun_prop
  rw [← map_comparableGapTriangle, integral_map hg.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ ∏ j ∈ I,
      (1 - (z.1 * U j + (z.2-z.1) * V j))) _)]
  simp only [add_sub_cancel_left]
  apply integral_comparableRow_raw_le I U V (fun j hj ↦ (hU j hj).1) (fun j hj ↦ (hV j hj).1)
    hSu hTv hS hT measurableSet_comparableGapTriangle
  intro z hz j hj
  exact (add_le_add (mul_le_of_le_one_right hz.1 (hU j hj).2)
    (mul_le_of_le_one_right hz.2.1 (hV j hj).2)).trans hz.2.2

/-- Weak and strict orientations of two independent unit scores differ by a null set. -/
theorem unitScorePairLaw_restrict_le_eq_lt :
    unitScorePairLaw.restrict {z | z.1 ≤ z.2} = unitScorePairLaw.restrict {z | z.1 < z.2} := by
  apply Measure.restrict_congr_set
  have h : ∀ᵐ z ∂unitScorePairLaw, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact Eventually.of_forall (fun x ↦ by simp [ae_iff])
  filter_upwards [h] with z hz
  exact propext (le_iff_lt_or_eq.trans (or_iff_left hz))

/-- The one-coordinate common-spouse row in the same normalization as the moved-spouse
row. Its quadratic remainder has constant 3. -/
theorem integral_comparableCommonRow_unitScore_le {ι : Type*} (I : Finset ι) (U : ι → ℝ)
    (hU : ∀ j ∈ I, U j ∈ Icc (0 : ℝ) 1) {S : ℝ} (hSu : ∑ j ∈ I, U j = S) (hS : 0 < S) :
    (∫ x, (∏ j ∈ I, (1 - x * U j)) ∂unitScoreLaw) ≤ S⁻¹ *
      Real.exp (-(∑ j ∈ I, (U j / S)^2) + 3 * (∑ j ∈ I, (U j / S)^2)^2) := by
  have hh := pittelRowIntegral_le I U (s := 1) zero_le_one (fun j hj ↦ (hU j hj).1)
    (fun j hj ↦ by simpa using (hU j hj).2) (hSu ▸ hS)
  dsimp only at hh
  rw [pittelRowIntegral, intervalIntegral.integral_of_le zero_le_one, hSu] at hh
  rw [unitScoreLaw, ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))]
  apply hh.trans
  simp_rw [div_pow, ← Finset.sum_div]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
    (-(∑ j ∈ I, U j ^ 2) / S^2 + 3*((∑ j ∈ I, U j ^ 2)/S^2)^2)) (inv_nonneg.mpr hS.le)
  rw [neg_div] at h
  apply le_trans (le_of_eq ?_) h
  field_simp
  ring

/-- Bridge the exact nonnegative no-block product to its real integral on a finite measure.
The cell factors need only lie in the unit interval almost everywhere on that measure. -/
theorem lintegral_comparable_cellProduct_eq {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (I : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ I, Measurable (f i))
    (hr : ∀ᵐ z ∂μ, ∀ i ∈ I, f i z ∈ Icc (0 : ℝ) 1) :
    (∫⁻ z, ∏ i ∈ I, (1 - ENNReal.ofReal (f i z)) ∂μ) =
      ENNReal.ofReal (∫ z, ∏ i ∈ I, (1 - f i z) ∂μ) := by
  let F (z : Ω) := ∏ i ∈ I, (1 - f i z)
  have hF : Measurable F := Finset.measurable_prod _ fun i hi ↦ measurable_const.sub (hf i hi)
  have hbound : ∀ᵐ z ∂μ, F z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hr] with z hz
    refine ⟨Finset.prod_nonneg (fun i hi ↦ sub_nonneg.mpr (hz i hi).2), ?_⟩
    exact Finset.prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr (hz i hi).2)
      (fun i hi ↦ sub_le_self _ (hz i hi).1)
  have hi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable 1 (hbound.mono
    fun z hz ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2)
  rw [ofReal_integral_eq_lintegral_ofReal hi (hbound.mono fun _ hz ↦ hz.1)]
  apply lintegral_congr_ae
  filter_upwards [hr] with z hz
  dsimp [F]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i hi ↦ sub_nonneg.mpr (hz i hi).2)]
  apply Finset.prod_congr rfl
  intro i hi'
  rw [ENNReal.ofReal_sub _ (hz i hi').1, ENNReal.ofReal_one]

private theorem ae_unitScorePair_box :
    ∀ᵐ z ∂unitScorePairLaw, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ x ∂unitScoreLaw, x ∈ Icc 0 1 := ae_restrict_mem measurableSet_Icc
  exact ((measurePreserving_fst (μ := unitScoreLaw) (ν := unitScoreLaw)).quasiMeasurePreserving.ae h).and
    ((measurePreserving_snd (μ := unitScoreLaw) (ν := unitScoreLaw)).quasiMeasurePreserving.ae h)

/-- The two-dimensional upper bound in the nonnegative integral convention of the exact
two-spouse density, including the weak-order event. -/
theorem lintegral_comparableRow_unitScores_le {ι : Type*} (I : Finset ι) (U V : ι → ℝ)
    (hU : ∀ j ∈ I, U j ∈ Icc (0 : ℝ) 1) (hV : ∀ j ∈ I, V j ∈ Icc (0 : ℝ) 1)
    {S T : ℝ} (hSu : ∑ j ∈ I, U j = S) (hTv : ∑ j ∈ I, V j = T)
    (hS : 0 < S) (hT : 0 < T) :
    (∫⁻ z in {z : ℝ × ℝ | z.1 ≤ z.2},
      (∏ j ∈ I, (1 - ENNReal.ofReal (z.1 * U j + (z.2-z.1) * V j))) ∂unitScorePairLaw) ≤
      ENNReal.ofReal ((S*T)⁻¹ * Real.exp
        (-(comparableRowPenalty I (fun j ↦ U j / S) (fun j ↦ V j / T)) +
          48 * (comparableRowPenalty I (fun j ↦ U j / S) (fun j ↦ V j / T))^2)) := by
  let D := {z : ℝ × ℝ | z.1 ≤ z.2}
  have ha : ∀ᵐ z ∂unitScorePairLaw.restrict D, ∀ j ∈ I,
      z.1 * U j + (z.2 - z.1) * V j ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_of_ae ae_unitScorePair_box,
      ae_restrict_mem (show MeasurableSet D from measurableSet_le measurable_fst measurable_snd)]
      with z hz hord
    change z.1 ≤ z.2 at hord
    intro j hj
    refine ⟨add_nonneg (mul_nonneg hz.1.1 (hU j hj).1) (mul_nonneg (sub_nonneg.mpr hord) (hV j hj).1), ?_⟩
    linarith [mul_le_of_le_one_right hz.1.1 (hU j hj).2,
      mul_le_of_le_one_right (sub_nonneg.mpr hord) (hV j hj).2, hz.2.2]
  rw [lintegral_comparable_cellProduct_eq (unitScorePairLaw.restrict D) I _
    (fun j _ ↦ by fun_prop) ha, unitScorePairLaw_restrict_le_eq_lt]
  exact ENNReal.ofReal_le_ofReal (integral_comparableRow_unitScores_le I U V hU hV hSu hTv hS hT)

/-- Nonnegative-integral form for a common spouse; the second independent score is unused. -/
theorem lintegral_comparableCommonRow_unitScores_le {ι : Type*} (I : Finset ι) (U : ι → ℝ)
    (hU : ∀ j ∈ I, U j ∈ Icc (0 : ℝ) 1) {S : ℝ} (hSu : ∑ j ∈ I, U j = S) (hS : 0 < S) :
    (∫⁻ z, (∏ j ∈ I, (1 - ENNReal.ofReal (z.1 * U j))) ∂unitScorePairLaw) ≤
      ENNReal.ofReal (S⁻¹ * Real.exp
        (-(∑ j ∈ I, (U j / S)^2) + 3 * (∑ j ∈ I, (U j / S)^2)^2)) := by
  rw [lintegral_comparable_cellProduct_eq unitScorePairLaw I _ (fun j _ ↦ by fun_prop)
    (ae_unitScorePair_box.mono fun z hz j hj ↦ ⟨mul_nonneg hz.1.1 (hU j hj).1,
      (mul_le_of_le_one_left (hU j hj).1 hz.1.2).trans (hU j hj).2⟩)]
  apply ENNReal.ofReal_le_ofReal
  have hp := integral_map (μ := unitScorePairLaw) measurable_fst.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ ∏ j ∈ I, (1 - x * U j)) _)
  rw [show unitScorePairLaw.map Prod.fst = unitScoreLaw from
    (measurePreserving_fst (μ := unitScoreLaw) (ν := unitScoreLaw)).map_eq] at hp
  exact hp.symm.trans_le (integral_comparableCommonRow_unitScore_le I U hU hSu hS)

end
end StableMatchingRefutation
