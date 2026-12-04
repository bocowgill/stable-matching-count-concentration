module
public import StableMatchingRefutation.ComparablePolarBulk
public import StableMatchingRefutation.ComparablePointwiseDecoded
public import StableMatchingRefutation.ComparableCentralPrefactor

/-! # Angular mean of the exact comparable-pair row product at fixed radial coordinates -/

@[expose] public section
open Filter MeasureTheory Set StableMarriage
open scoped ENNReal
namespace StableMatchingRefutation
open scoped Topology

/-- Common coefficient for the angular integral, including every exceptional direction. -/
noncomputable def comparableCentralAngularFactor (n : ℕ) : ℝ :=
  comparableCentralPrefactor n +
    Real.exp 48 * ((3 + 88 / comparableCentralTolerance n ^ 2) / n)

theorem tendsto_comparableCentralAngularFactor :
    Tendsto comparableCentralAngularFactor atTop (𝓝 (Real.exp (-1))) := by
  unfold comparableCentralAngularFactor
  simpa only [mul_zero, add_zero] using tendsto_comparableCentralPrefactor.add
    (tendsto_comparableCentralAngleException.const_mul (Real.exp 48))

/-- A uniformly bounded exceptional set costs its probability, not its ambient mass. -/
private theorem lintegral_of_angular_split {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {E : Set Ω} (hE : MeasurableSet E)
    (F : Ω → ℝ≥0∞) {r c b p : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hp : ν.real E ≤ p)
    (hF : ∀ᵐ z ∂ν, (z ∉ E → F z ≤ ENNReal.ofReal (r*c)) ∧
      (z ∈ E → F z ≤ ENNReal.ofReal (r*b))) :
    (∫⁻ z, F z ∂ν) ≤ ENNReal.ofReal (r * (c + b*p)) := by
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (r*c) + E.indicator (fun _ ↦ ENNReal.ofReal (r*b)) z ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hF] with z hz
      by_cases he : z ∈ E
      · simp only [indicator_of_mem he]; exact (hz.2 he).trans le_add_self
      · simpa only [indicator_of_notMem he, add_zero] using hz.1 he
    _ = ENNReal.ofReal (r*c+(r*b)*ν.real E) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_const hE, ENNReal.ofReal_add (mul_nonneg hr hc)
          (mul_nonneg (mul_nonneg hr hb) measureReal_nonneg),
        ENNReal.ofReal_mul (mul_nonneg hr hb), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hr hb)])

namespace ComparablePolar

/-- Central angular-average bound at fixed positive minima and gap radii. The exceptional
angles are integrated using the capped row-Laplace envelope on the original cube. -/
theorem lintegral_rowIntegrand_decode_le_bulk {n m : ℕ} (A B : Matching n)
    (e : Fin m ≃ PairMovedWoman A B) {ξ η ε c : ℝ} (hn : 2 ≤ n) (hm : 3 ≤ m)
    (hnm : n ≤ 2*m) (hξ : 0 < ξ) (hη : 0 < η) (hε : 0 < ε)
    (hτ : 2 * comparableAngleCap n < 1)
    (hδ : 48 * (3 * comparableAngleCap n / (1-2*comparableAngleCap n)) ≤ 1)
    (hc : comparableSharpFactor n m (ξ/(ξ+η)) ε ≤ c) :
    (∫⁻ a, rowIntegrand A B e (decode ξ η a) ∂angles n m) ≤
      ENNReal.ofReal (((ξ+η)^n*ξ^m)⁻¹ * (c + Real.exp 48 * ((3+88/ε^2)/n))) := by
  let r := ((ξ+η)^n*ξ^m)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcn : 0 ≤ c := (Real.exp_pos _).le.trans hc
  apply lintegral_of_angular_split (angles n m) (measurableSet_comparableAngularBulk _ ε).compl _
    hr hcn (Real.exp_pos 48).le (comparableAngularBulk_compl_le hm hnm (movedEmbedding e) hε)
  have hsupport : ∀ᵐ a ∂angles n m, ((∀ j, 0 ≤ a.1 j) ∧ ∑ j, a.1 j = 1) ∧
      ((∀ j, 0 ≤ a.2 j) ∧ ∑ j, a.2 j = 1) := by
    unfold angles
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_spouseAngularLaw (by omega : 0 < n)),
      measurePreserving_snd.quasiMeasurePreserving.ae (ae_spouseAngularLaw (by omega : 0 < m))] with z hz hz'
    exact ⟨hz,hz'⟩
  filter_upwards [hsupport, ae_rowIntegrand_decode_le_coarse (by omega) (by omega) A B e hξ hη]
    with z hz hcoarse
  constructor
  · intro h
    have ha := rowIntegrand_decode_le_bulk A B e hn (by omega) hξ hη.le z hz.1.1 hz.2.1 hz.1.2 hz.2.2
      (not_not.mp h) hτ hδ
    apply ha.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = r * comparableSharpFactor n m (ξ/(ξ+η)) ε := by simp [r, mul_inv_rev, inv_pow]; ring
      _ ≤ r * c := mul_le_mul_of_nonneg_left hc hr
  · intro _
    apply hcoarse.trans (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_mul_of_nonneg_left (min_le_left 1 ξ) (mul_nonneg hr (Real.exp_pos _).le)).trans_eq
      (mul_one _)

/-- Uniform angular domination for all central fixed label pairs and all admissible
positive radii with small minima share. No distributional hypotheses remain. -/
theorem eventually_lintegral_rowIntegrand_decode_le_central :
    ∀ᶠ n : ℕ in atTop, ∀ (m k : ℕ), m+k=n → (k : ℝ) ≤ n/(Real.log n)^4 →
      ∀ (A B : Matching n) (e : Fin m ≃ PairMovedWoman A B) (ξ η : ℝ), 0 < ξ → 0 < η →
      ξ/(ξ+η) ≤ (k : ℝ)/n * Real.log n →
      (∫⁻ a, rowIntegrand A B e (decode ξ η a) ∂angles n m) ≤
        ENNReal.ofReal (((ξ+η)^n*ξ^m)⁻¹ * comparableCentralAngularFactor n) := by
  filter_upwards [eventually_comparableCentralParameters, eventually_comparableSharpFactor_le_centralPrefactor,
    eventually_ge_atTop (2 : ℕ)] with n hp hF hn
  intro m k hnk hk A B e ξ η hξ hη hshare
  obtain ⟨he, _, _, hτ, hδ, hdim⟩ := hp
  obtain ⟨hm,hnm⟩ := hdim m k hnk hk
  exact lintegral_rowIntegrand_decode_le_bulk A B e hn hm hnm hξ hη he hτ hδ
    (hF m k _ hnk (by omega) hk hshare)

end ComparablePolar
end StableMatchingRefutation
