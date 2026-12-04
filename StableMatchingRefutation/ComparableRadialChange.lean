module

public import Mathlib

/-! # Radial and angular coordinates for the comparable-pair integral

The positive spouse-score sums ξ, η are parametrized by their total x and the
share q = ξ / x. We use Tonelli, translation, and one-dimensional dilation so
the change of variables holds with arbitrary nonnegative Borel weights.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace StableMatchingRefutation

private theorem comparable_translate_quadrant {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ξ : ℝ in Ioi 0, ∫⁻ η : ℝ in Ioi 0, F (ξ,η)) =
      ∫⁻ x : ℝ in Ioi 0, ∫⁻ ξ : ℝ in Ioo 0 x, F (ξ,x-ξ) := by
  classical
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  let G := S.indicator (fun p : ℝ × ℝ ↦ F (p.1,p.2-p.1))
  have hG : Measurable G :=
    (hF.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))).indicator hS
  calc
    _ = ∫⁻ ξ : ℝ, ∫⁻ η : ℝ, G (ξ,η+ξ) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro ξ
      by_cases hξ : 0 < ξ
      · rw [indicator_of_mem (show ξ ∈ Ioi 0 from hξ), ← lintegral_indicator measurableSet_Ioi]
        apply lintegral_congr
        intro η
        by_cases hη : 0 < η <;> simp [G, S, Set.indicator, hξ, hη]
      · simp [G, S, Set.indicator, hξ]
    _ = ∫⁻ ξ : ℝ, ∫⁻ x : ℝ, G (ξ,x) := by
      exact lintegral_congr fun ξ ↦ lintegral_add_right_eq_self (fun x : ℝ ↦ G (ξ,x)) ξ
    _ = ∫⁻ x : ℝ, ∫⁻ ξ : ℝ, G (ξ,x) := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro x
      by_cases hx : 0 < x
      · rw [indicator_of_mem (show x ∈ Ioi 0 from hx), ← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro ξ
        rfl
      · rw [indicator_of_notMem (show x ∉ Ioi 0 from hx), ← lintegral_zero]
        apply lintegral_congr
        intro ξ
        exact indicator_of_notMem (fun h : (ξ,x) ∈ S ↦ hx (h.1.trans h.2)) _

private theorem comparable_dilate_interval {x : ℝ} (hx : 0 < x) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ ξ in Ioo 0 x, f ξ) = ∫⁻ q : ℝ in Ioo 0 1, ENNReal.ofReal x * f (x*q) := by
  have hpre : (x * ·) ⁻¹' Ioo (0 : ℝ) x = Ioo 0 1 := by
    ext q
    change (0 < x * q ∧ x * q < x) ↔ 0 < q ∧ q < 1
    simp [hx, mul_lt_iff_lt_one_right]
  have hmap : (volume.restrict (Ioo (0 : ℝ) 1)).map (x * ·) =
      ENNReal.ofReal x⁻¹ • volume.restrict (Ioo 0 x) := by
    rw [← hpre, ← Measure.restrict_map (measurable_const_mul _) measurableSet_Ioo,
      Real.map_volume_mul_left hx.ne', abs_of_pos (inv_pos.mpr hx), Measure.restrict_smul]
  have hm : Measurable (fun q : ℝ ↦ f (x*q)) := hf.comp (measurable_const_mul x)
  rw [lintegral_const_mul _ hm, ← lintegral_map hf
    (measurable_const_mul _), hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hx.le, mul_inv_cancel₀ hx.ne', ENNReal.ofReal_one, one_mul]

/-- Positive-quadrant change of variables, with the full Jacobian x. -/
theorem lintegral_comparableRadialChange {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ξ : ℝ in Ioi 0, ∫⁻ η : ℝ in Ioi 0, F (ξ,η)) =
      ∫⁻ x : ℝ in Ioi 0, ∫⁻ q : ℝ in Ioo 0 1, ENNReal.ofReal x * F (x*q,x*(1-q)) := by
  rw [comparable_translate_quadrant hF]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have h := comparable_dilate_interval hx (f := fun ξ ↦ F (ξ,x-ξ)) (hF.comp
    (measurable_id.prodMk (measurable_const.sub measurable_id)))
  simpa only [Function.comp_apply, id_eq, mul_sub, mul_one] using h

private theorem comparable_jacobian_weight (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    x * ((x*q)^(n-1) * (x*(1-q))^(m-1) / (x^n * (x*q)^m)) =
      x⁻¹ * (q^(n-1)/q^m) * (1-q)^(m-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one, mul_pow, pow_succ]
  field_simp [hx.ne', hq.ne']

/-- Exact weighted change of variables for all positive m,n, including m=n.
Any measurable test of the total and the share is retained on both sides. -/
theorem comparableRadialChange_ratio {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ξ : ℝ in Ioi 0, ∫⁻ η : ℝ in Ioi 0,
      ENNReal.ofReal (ξ^(n-1)*η^(m-1)/((ξ+η)^n*ξ^m)) * H (ξ+η,ξ/(ξ+η))) =
      ∫⁻ x : ℝ in Ioi 0, ∫⁻ q : ℝ in Ioo 0 1,
        ENNReal.ofReal (x⁻¹ * (q^(n-1)/q^m) * (1-q)^(m-1)) * H (x,q) := by
  let F (p : ℝ × ℝ) := ENNReal.ofReal (p.1^(n-1)*p.2^(m-1)/((p.1+p.2)^n*p.1^m)) *
    H (p.1+p.2,p.1/(p.1+p.2))
  have hF : Measurable F := by dsimp [F]; fun_prop
  refine (lintegral_comparableRadialChange hF).trans ?_
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro q hq
  have hpos : 0 < x := hx
  have hxq : x*q+x*(1-q) = x := by ring
  simp only [F, hxq, mul_div_cancel_left₀ q hpos.ne', ← mul_assoc,
    ← ENNReal.ofReal_mul hpos.le, comparable_jacobian_weight n m hn hm hpos hq.1]

/-- In the non-endpoint range the angular factor is the beta density with
parameters n−m and m. Multiplying H by an indicator restricts the exact identity
to any Borel window, including x≤n and xq<1. -/
theorem comparableRadialChange {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ξ : ℝ in Ioi 0, ∫⁻ η : ℝ in Ioi 0,
      ENNReal.ofReal (ξ^(n-1)*η^(m-1)/((ξ+η)^n*ξ^m)) * H (ξ+η,ξ/(ξ+η))) =
      ∫⁻ x : ℝ in Ioi 0, ∫⁻ q : ℝ in Ioo 0 1,
        ENNReal.ofReal (x⁻¹ * q^(n-m-1) * (1-q)^(m-1)) * H (x,q) := by
  rw [comparableRadialChange_ratio (hm.trans hmn) hm hH]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x _
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro q hq
  have hpow : q^(n-1) / q^m = q^(n-m-1) := by
    rw [show n-1 = (n-m-1)+m by omega, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ hq.1.ne')]
  simp only [hpow]

/-- The same identity with a finite total-score cutoff and angular integration
first. The inner radial integral can be used directly with a damped-window bound. -/
theorem comparableRadialChange_window {n m : ℕ} (hm : 0 < m) (hmn : m < n) (A : ℝ)
    {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ξ : ℝ in Ioi 0, ∫⁻ η : ℝ in Ioi 0,
      ENNReal.ofReal (ξ^(n-1)*η^(m-1)/((ξ+η)^n*ξ^m)) *
        (if ξ+η ≤ A then H (ξ+η,ξ/(ξ+η)) else 0)) =
      ∫⁻ q : ℝ in Ioc 0 1, (∫⁻ x : ℝ in Ioc 0 A, ENNReal.ofReal x⁻¹ * H (x,q)) *
        ENNReal.ofReal (q^(n-m-1)*(1-q)^(m-1)) := by
  let H' (p : ℝ × ℝ) := if p.1 ≤ A then H p else 0
  have hH' : Measurable H' := Measurable.ite
    (measurableSet_le measurable_fst measurable_const) hH measurable_const
  let b (q : ℝ) := q^(n-m-1)*(1-q)^(m-1)
  let G (p : ℝ × ℝ) := ENNReal.ofReal (p.1⁻¹ * b p.2) * H' p
  have hG : Measurable G := by
    dsimp only [G,b]
    exact Measurable.mul (by fun_prop) hH'
  calc
    _ = ∫⁻ x : ℝ in Ioi 0, ∫⁻ q : ℝ in Ioo 0 1, G (x,q) := by
      simpa only [G, b, H', mul_assoc] using comparableRadialChange hm hmn hH'
    _ = ∫⁻ q : ℝ in Ioo 0 1, ∫⁻ x : ℝ in Ioi 0, G (x,q) :=
      lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      rw [restrict_Ioo_eq_restrict_Ioc]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro q _
      have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal x⁻¹ * H (x,q)) :=
        (by fun_prop : Measurable (fun x : ℝ ↦ ENNReal.ofReal x⁻¹)).mul
          (hH.comp (measurable_id.prodMk measurable_const))
      change (∫⁻ x in Ioi (0 : ℝ), G (x,q)) =
        (∫⁻ x : ℝ in Ioc 0 A, ENNReal.ofReal x⁻¹ * H (x,q)) * ENNReal.ofReal (b q)
      rw [← lintegral_mul_const _ hmeas,
        show Ioc (0 : ℝ) A = Iic A ∩ Ioi 0 by rw [inter_comm, Ioi_inter_Iic],
        ← Measure.restrict_restrict measurableSet_Iic,
        ← lintegral_indicator measurableSet_Iic]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change 0 < x at hx
      by_cases h : x ≤ A
      · simp only [G,b,H',h,ite_eq_left,indicator_of_mem (show x ∈ Iic A from h),
          ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)]
        ac_rfl
      · simp only [G,H',h,ite_false,mul_zero,indicator_of_notMem (show x ∉ Iic A from h)]

/-- The retained factor min(1,ξ) is exactly min(1,qx) in the radial integral;
this is the form of the damping estimate for the comparable-size sum. -/
theorem comparableRadialChange_damped {n m : ℕ} (hm : 0 < m) (hmn : m < n) (A : ℝ) :
    (∫⁻ ξ : ℝ in Ioi 0, ∫⁻ η : ℝ in Ioi 0,
      ENNReal.ofReal (ξ^(n-1)*η^(m-1)/((ξ+η)^n*ξ^m)) *
        (if ξ+η ≤ A then ENNReal.ofReal (min 1 ξ) else 0)) =
      ∫⁻ q : ℝ in Ioc 0 1, (∫⁻ x : ℝ in Ioc 0 A, ENNReal.ofReal (min 1 (q*x)/x)) *
        ENNReal.ofReal (q^(n-m-1)*(1-q)^(m-1)) := by
  let H (p : ℝ × ℝ) := ENNReal.ofReal (min 1 (p.2*p.1))
  have h := comparableRadialChange_window hm hmn A (H := H) (by dsimp [H]; fun_prop)
  refine Eq.trans ?_ (h.trans ?_)
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro ξ hξ
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro η hη
    have hne : ξ+η ≠ 0 := (add_pos hξ hη).ne'
    simp only [H, div_mul_cancel₀ ξ hne]
  · apply setLIntegral_congr_fun measurableSet_Ioc
    intro q _
    apply congrArg (· * _)
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [H, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.1.le), div_eq_inv_mul]

end StableMatchingRefutation
