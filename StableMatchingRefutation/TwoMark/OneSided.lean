module

public import StableMatchingRefutation.SingleMark

/-! # Only an upper asymptotic is needed for comparable pairs

The squared retained count also supplies the lower bound, once the retained
first moment and the negligible incomparable-pair term are known. -/

@[expose] public section

open Filter MeasureTheory StableMarriage
open scoped Topology

namespace StableMatchingRefutation

private theorem capStat_integrable (n : ℕ) (f : Profile n × Finset (Matching n) → ℝ) :
    Integrable (fun x ↦ f (profileOfScores x, retained x)) (continuousScoreLaw n) :=
  Integrable.of_finite.comp_measurable ((measurable_profileOfScores n).prodMk (measurable_retained n))

/-- The normalized comparable-pair mean is bounded below by an expression whose
limit is one whenever the normalized retained incomparable-pair mean vanishes. -/
theorem comparableMass_lower_from_retention (n : ℕ) :
    2 * (∫ x, normalized n x ∂continuousScoreLaw n) - 1 -
      1 / expectedNumStableMatchings n - (∫ x, incomparableMass n x ∂continuousScoreLaw n) ≤
      ∫ x, comparableMass n x ∂continuousScoreLaw n := by
  have hz : Integrable (normalized n) (continuousScoreLaw n) :=
    capStat_integrable n fun a ↦ a.2.card / expectedNumStableMatchings n
  have hz₂ : Integrable (fun x ↦ normalized n x ^ 2) (continuousScoreLaw n) :=
    capStat_integrable n fun a ↦ (a.2.card / expectedNumStableMatchings n : ℝ)^2
  have hd : Integrable (fun x ↦ full n x / expectedNumStableMatchings n) (continuousScoreLaw n) :=
    capStat_integrable n fun a ↦ (numStableMatchings a.1 : ℝ) / expectedNumStableMatchings n /
      expectedNumStableMatchings n
  have hc : Integrable (comparableMass n) (continuousScoreLaw n) :=
    capStat_integrable n fun a ↦ (pairs (stableSet a.1) a.1 true : ℝ) / expectedNumStableMatchings n^2
  have hi : Integrable (incomparableMass n) (continuousScoreLaw n) :=
    capStat_integrable n fun a ↦ (pairs a.2 a.1 false : ℝ) / expectedNumStableMatchings n^2
  have h := integral_mono hz₂ ((hd.add hc).add hi) (sq_le_pairs n)
  change _ ≤ ∫ x, full n x / expectedNumStableMatchings n + comparableMass n x + incomparableMass n x
    ∂continuousScoreLaw n at h
  have hdc : Integrable (fun x ↦ full n x / expectedNumStableMatchings n + comparableMass n x)
    (continuousScoreLaw n) := hd.add hc
  rw [integral_add hdc hi, integral_add hd hc, integral_div, expected_full] at h
  have h₀ : 0 ≤ ∫ x, (normalized n x - 1)^2 ∂continuousScoreLaw n := integral_nonneg fun _ ↦ sq_nonneg _
  rw [centered_integral hz hz₂] at h₀
  linarith

/-- Pittel's first moment also makes the diagonal of the pair sum negligible. -/
theorem tendsto_inv_expectedNumStableMatchings :
    Tendsto (fun n ↦ 1 / expectedNumStableMatchings n) atTop (𝓝 0) := by
  let scale (n : ℕ) : ℝ := n * Real.log n
  have hs : Tendsto scale atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hc : 0 < (Real.exp 1)⁻¹ := by positivity
  have hμ : Tendsto expectedNumStableMatchings atTop atTop := by
    apply (tendsto_expectedNumStableMatchings_div_size_log.pos_mul_atTop hc hs).congr'
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hμ)

/-- No *lower* estimate on comparable pairs is needed as a separate input. -/
theorem comparableMass_tendsto_of_upper_and_twoMark
    (hu : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      expectedComparablePairs n / expectedNumStableMatchings n ^ 2 ≤ 1 + δ)
    (hi : Tendsto (fun n ↦ ∫ x, incomparableMass n x ∂continuousScoreLaw n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, comparableMass n x ∂continuousScoreLaw n) atTop (𝓝 1) := by
  have hl := (((retained_firstMoment.const_mul 2).sub_const 1).sub
    tendsto_inv_expectedNumStableMatchings).sub hi
  have hl' : Tendsto (fun n ↦ 2 * (∫ x, normalized n x ∂continuousScoreLaw n) - 1 -
      1 / expectedNumStableMatchings n - (∫ x, incomparableMass n x ∂continuousScoreLaw n))
      atTop (𝓝 1) := by convert hl using 1; norm_num
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [(tendsto_order.mp hl').1 b hb] with n hn
    exact lt_of_lt_of_le hn (comparableMass_lower_from_retention n)
  · intro b hb
    filter_upwards [hu ((b-1)/2) (by linarith)] with n hn
    rw [integral_comparableMass]
    linarith

/-- Exact remaining one-sided inputs for the refutation and the stronger L¹ conclusion. -/
theorem refutation_and_l1_of_upper_and_twoMark
    (hu : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      expectedComparablePairs n / expectedNumStableMatchings n ^ 2 ≤ 1 + δ)
    (htwo : Tendsto (fun n ↦ (∑ ab : Matching n × Matching n, (continuousScoreLaw n).real
      {x | ab ∈ incLabels x}) / expectedNumStableMatchings n ^ 2) atTop (𝓝 0)) :
    ¬ Nonconcentration ∧
      Tendsto (fun n ↦ ∫ p, |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|
        ∂(uniformProfile n).toMeasure) atTop (𝓝 0) := by
  have hi := htwo.congr fun n ↦ (incomparableMass_eq_label_sum n).symm
  have hc := comparableMass_tendsto_of_upper_and_twoMark hu hi
  exact ⟨refutation_of_pair_estimates tendsto_inv_expectedNumStableMatchings retained_firstMoment hc hi,
    l1_concentration_of_pair_estimates tendsto_inv_expectedNumStableMatchings retained_firstMoment hc hi⟩

end StableMatchingRefutation
