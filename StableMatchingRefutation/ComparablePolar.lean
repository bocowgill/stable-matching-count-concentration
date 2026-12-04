module

public import StableMatchingRefutation.SingleMark.PittelSimplexRadial

/-! # Two independent angular variables for a comparable pair

Use the positive-orthant radial/angular identity first for the minima and then for the gaps.
The two dimensions need not agree.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace StableMatchingRefutation
namespace ComparablePolar

abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Lebesgue measure on the closed nonnegative coordinate orthant. -/
noncomputable def orthant (n : ℕ) : Measure (Vec n) :=
  volume.restrict {x | ∀ i, 0 ≤ x i}

instance (n : ℕ) : SigmaFinite (orthant n) := by unfold orthant; infer_instance

/-- The two independent simplex angles. -/
noncomputable def angles (n m : ℕ) := (spouseAngularLaw n).prod (spouseAngularLaw m)

instance (n m : ℕ) : IsProbabilityMeasure (angles n m) := by unfold angles; infer_instance

/-- Rescale the minima and the gaps separately by their total masses. -/
def decode {n m : ℕ} (s t : ℝ) (a : Vec n × Vec m) : Vec n × Vec m :=
  (fun i ↦ s * a.1 i, fun i ↦ t * a.2 i)

/-- Full two-block disintegration, with the two radii outermost and the independent
angles innermost. -/
theorem lintegral_twoOrthants {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f : Vec n × Vec m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂(orthant n).prod (orthant m)) =
      ∫⁻ s, ∫⁻ t, ∫⁻ a, f (decode s t a) ∂angles n m ∂spouseRadialLaw m ∂spouseRadialLaw n := by
  rw [lintegral_prod _ hf.aemeasurable]
  rw [show (∫⁻ x, ∫⁻ y, f (x, y) ∂orthant m ∂orthant n) =
    ∫⁻ s, ∫⁻ a, ∫⁻ y, f (fun i ↦ s * a i, y) ∂orthant m ∂spouseAngularLaw n ∂spouseRadialLaw n
    from lintegral_spouseRadialAngular hn hf.lintegral_prod_right']
  refine lintegral_congr fun s ↦ ?_
  calc
    _ = ∫⁻ a, ∫⁻ t, ∫⁻ b, f (decode s t (a, b)) ∂spouseAngularLaw m ∂spouseRadialLaw m
          ∂spouseAngularLaw n := by
      refine lintegral_congr fun a ↦ ?_
      exact lintegral_spouseRadialAngular hm (hf.comp (measurable_const.prodMk measurable_id))
    _ = ∫⁻ t, ∫⁻ a, ∫⁻ b, f (decode s t (a, b)) ∂spouseAngularLaw m ∂spouseAngularLaw n
          ∂spouseRadialLaw m := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      exact (show Measurable (fun p : (Vec n × ℝ) × Vec m ↦
        f (decode s p.1.2 (p.1.1, p.2))) from hf.comp (by unfold decode; fun_prop)).lintegral_prod_right'
    _ = _ := by
      refine lintegral_congr fun t ↦ ?_
      exact (lintegral_prod _ ((hf.comp (by unfold decode; fun_prop)).aemeasurable)).symm

/-- Radial volume density on the positive real line in dimension `d`. -/
noncomputable def density (d : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (d - 1) / ((d - 1).factorial : ℝ))

theorem lintegral_radial_density (d : ℕ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ s, g s ∂spouseRadialLaw d) = ∫⁻ s in Ioi (0 : ℝ), density d s * g s := by
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (show Measurable (density d) by unfold density; fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g

/-- Explicit double density on the positive real radii. -/
theorem lintegral_twoOrthants_density {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f : Vec n × Vec m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂(orthant n).prod (orthant m)) =
      ∫⁻ s in Ioi (0 : ℝ), density n s * ∫⁻ t in Ioi (0 : ℝ), density m t *
        ∫⁻ a, f (decode s t a) ∂angles n m := by
  rw [lintegral_twoOrthants hn hm hf, lintegral_radial_density]
  simp_rw [lintegral_radial_density]

/-- Angular average controlled by a weighted good-angle factor and the probability
of an exceptional set. The envelope on exceptional angles may be different. -/
theorem lintegral_angles_le {n m : ℕ} {f c : Vec n × Vec m → ℝ≥0∞}
    (hc : Measurable c) {G B : ℝ≥0∞} {E : Set (Vec n × Vec m)} (hE : MeasurableSet E)
    (h : ∀ᵐ a ∂angles n m, (a ∉ E → f a ≤ G * c a) ∧ (a ∈ E → f a ≤ B)) :
    (∫⁻ a, f a ∂angles n m) ≤ G * (∫⁻ a, c a ∂angles n m) + B * angles n m E := by
  calc
    _ ≤ ∫⁻ a, G * c a + E.indicator (fun _ ↦ B) a ∂angles n m := by
      apply lintegral_mono_ae
      filter_upwards [h] with a ha
      by_cases hmem : a ∈ E
      · exact (ha.2 hmem).trans (by simp only [indicator_of_mem hmem]; exact le_add_self)
      · simpa only [indicator_of_notMem hmem, add_zero] using ha.1 hmem
    _ = _ := by
      rw [lintegral_add_left (show Measurable (fun a ↦ G * c a) from measurable_const.mul hc),
        lintegral_const_mul _ hc,
        lintegral_indicator_const hE]

/-- Numerator bound for arbitrary radial envelopes (including radial bulk cutoffs).
The angular factor and exceptional set may themselves vary with the two radii. -/
theorem lintegral_twoOrthants_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f : Vec n × Vec m → ℝ≥0∞} (hf : Measurable f)
    (G B : ℝ → ℝ → ℝ≥0∞) (c : ℝ → ℝ → Vec n × Vec m → ℝ≥0∞)
    (E : ℝ → ℝ → Set (Vec n × Vec m))
    (hc : ∀ s t, Measurable (c s t)) (hE : ∀ s t, MeasurableSet (E s t))
    (h : ∀ᵐ s ∂spouseRadialLaw n, ∀ᵐ t ∂spouseRadialLaw m, ∀ᵐ a ∂angles n m,
      (a ∉ E s t → f (decode s t a) ≤ G s t * c s t a) ∧
      (a ∈ E s t → f (decode s t a) ≤ B s t)) :
    (∫⁻ x, f x ∂(orthant n).prod (orthant m)) ≤
      ∫⁻ s, ∫⁻ t, (G s t * (∫⁻ a, c s t a ∂angles n m) + B s t * angles n m (E s t))
        ∂spouseRadialLaw m ∂spouseRadialLaw n := by
  rw [lintegral_twoOrthants hn hm hf]
  apply lintegral_mono_ae
  filter_upwards [h] with s hs
  apply lintegral_mono_ae
  filter_upwards [hs] with t ht
  exact lintegral_angles_le (hc s t) (hE s t) ht

end ComparablePolar
end StableMatchingRefutation
