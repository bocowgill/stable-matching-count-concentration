module

public import StableMatchingRefutation.ComparablePolarRows
public import StableMatchingRefutation.ComparableRadialChange
public import StableMatchingRefutation.ComparableThreeError
public import StableMatchingRefutation.ComparableBulkAverage

/-! # Comparable labels: from angular envelopes to the integrated beta bound -/

@[expose] public section

open Filter MeasureTheory Set StableMarriage
open scoped ENNReal BigOperators
namespace StableMatchingRefutation
open ComparablePolar
noncomputable section

private def sectorRadialFactor (n k τ c C ε : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (p.1*p.2)) *
    ((ENNReal.ofReal (c+C*ε) + (if p.1*p.2 ≤ 1 then ENNReal.ofReal C else 0)) +
      (if k*τ < n*p.2 then ENNReal.ofReal C else 0))

private theorem measurable_sectorRadialFactor (n k τ c C ε : ℝ) :
    Measurable (sectorRadialFactor n k τ c C ε) := by
  unfold sectorRadialFactor
  apply Measurable.mul (by fun_prop)
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ 1} :=
    measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
  have h2 : MeasurableSet {p : ℝ × ℝ | k*τ < n*p.2} :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_snd)
  have hl : Measurable (fun p : ℝ × ℝ ↦ if p.1*p.2 ≤ 1 then ENNReal.ofReal C else 0) :=
    Measurable.ite h1 measurable_const measurable_const
  have hr : Measurable (fun p : ℝ × ℝ ↦ if k*τ < n*p.2 then ENNReal.ofReal C else 0) :=
    Measurable.ite h2 measurable_const measurable_const
  exact ((measurable_const (a := ENNReal.ofReal (c+C*ε))).add hl).add hr

private theorem sectorRadialFactor_div {n k τ c C ε q x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal x⁻¹ * sectorRadialFactor n k τ c C ε (x,q) =
      comparableThreeErrorEnvelope n k τ c C ε q x := by
  unfold sectorRadialFactor comparableThreeErrorEnvelope comparableRadialDensity
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)]
  have heq : x⁻¹ * min 1 (x*q) = min 1 (q*x) / x := by rw [mul_comm x q, div_eq_inv_mul]
  rw [heq]
  by_cases h1 : x*q ≤ 1 <;> by_cases h2 : k*τ < n*q <;>
    simp [h1,h2,mul_add] <;> ac_rfl

/-- Remove the two angular-density factorials, then use the positive-quadrant
Jacobian and interchange the radial and beta variables. The angular envelope can
encode arbitrary sharp and exceptional windows. -/
theorem comparableSector_le_window {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν)
    (H : ℝ × ℝ → ℝ≥0∞) (hH : Measurable H)
    (hrow : ∀ s > 0, ∀ t > 0, (∫⁻ a, rowIntegrand μ ν e (decode s t a) ∂angles n m) ≤
      ENNReal.ofReal (((s+t)^n*s^m)⁻¹) * (if s+t ≤ n then H (s+t,s/(s+t)) else 0)) :
    continuousScoreLaw n (twoStableOrientationEvent μ ν Finset.univ Finset.univ) ≤
      ENNReal.ofReal (((n-1).factorial * ((m-1).factorial : ℝ))⁻¹) *
      ∫⁻ q : ℝ in Ioc 0 1, (∫⁻ x : ℝ in Ioc 0 (n : ℝ), ENNReal.ofReal x⁻¹ * H (x,q)) *
        ENNReal.ofReal (q^(n-m-1)*(1-q)^(m-1)) := by
  let K := ENNReal.ofReal (((n-1).factorial * ((m-1).factorial : ℝ))⁻¹)
  rw [measure_full_orientation_eq_polar (hm.trans hmn) hm μ ν e, ← comparableRadialChange_window hm hmn _ hH,
    ← lintegral_const_mul' K _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioi
  intro s hs
  rw [← lintegral_const_mul' (density n s) _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' K _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  change 0 < s at hs
  change 0 < t at ht
  apply (mul_le_mul_right (mul_le_mul_right (hrow s hs t ht) (density m t)) (density n s)).trans_eq
  simp only [← mul_assoc]
  congr 1
  dsimp [K, density]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Combine the uniform angular estimate in the main sector and the damped coarse
estimate elsewhere. The beta parameters are exactly the common and moved counts. -/
theorem comparableSector_threeError_le (i j : ℕ) {n m : ℕ}
    (hn : n = i+j+2) (hm : m = j+1) (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν)
    (τ c C ε : ℝ) (hτ : 0 < τ) (hc : 0 ≤ c) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hzero : ∀ s > 0, ∀ t > 0, (n : ℝ) < s+t →
      (∫⁻ a, rowIntegrand μ ν e (decode s t a) ∂angles n m) = 0)
    (hcoarse : ∀ (s : ℝ), 0 < s → ∀ (t : ℝ), 0 < t → s+t ≤ n →
      (∫⁻ a, rowIntegrand μ ν e (decode s t a) ∂angles n m) ≤
        ENNReal.ofReal (((s+t)^n*s^m)⁻¹ * C * min 1 s))
    (hsharp : ∀ (s : ℝ), 0 < s → ∀ (t : ℝ), 0 < t → s+t ≤ n → 1 < s → (n : ℝ)*(s/(s+t)) ≤ (i+1)*τ →
      (∫⁻ a, rowIntegrand μ ν e (decode s t a) ∂angles n m) ≤
        ENNReal.ofReal (((s+t)^n*s^m)⁻¹ * (c+C*ε))) :
    continuousScoreLaw n (twoStableOrientationEvent μ ν Finset.univ Finset.univ) ≤
      ENNReal.ofReal (((n-1).factorial * ((m-1).factorial : ℝ))⁻¹ *
        ((i.factorial : ℝ)*j.factorial/(i+j+1).factorial) *
          ((c+C*ε)*(1+Real.log (1+((i:ℝ)+1))) + C*(1+(1+Real.log n)/τ))) := by
  let H := sectorRadialFactor n (i+1) τ c C ε
  have hav (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) :
      (∫⁻ a, rowIntegrand μ ν e (decode s t a) ∂angles n m) ≤
      ENNReal.ofReal (((s+t)^n*s^m)⁻¹) * (if s+t ≤ n then H (s+t,s/(s+t)) else 0) := by
    have hst : 0 < s+t := add_pos hs ht
    have hq : (s+t) * (s/(s+t)) = s := by field_simp
    by_cases hsz : s+t ≤ n
    · rw [ite_eq_left hsz]
      simp only [H, sectorRadialFactor, hq]
      by_cases hlo : s ≤ 1
      · apply (hcoarse s hs t ht hsz).trans
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc,
          ite_eq_left hlo]
        rw [mul_comm (ENNReal.ofReal C) (ENNReal.ofReal (min 1 s))]
        apply mul_le_mul_right
        apply mul_le_mul_right
        exact (le_add_left le_rfl).trans (le_add_right le_rfl)
      · by_cases hhi : (i+1)*τ < (n : ℝ)*(s/(s+t))
        · apply (hcoarse s hs t ht hsz).trans
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc,
            ite_eq_left hhi, ite_eq_right hlo, add_zero]
          rw [mul_comm (ENNReal.ofReal C) (ENNReal.ofReal (min 1 s))]
          apply mul_le_mul_right
          apply mul_le_mul_right
          exact le_add_left le_rfl
        · apply (hsharp s hs t ht hsz (lt_of_not_ge hlo) (le_of_not_gt hhi)).trans
          rw [ENNReal.ofReal_mul (show 0 ≤ ((s+t)^n*s^m)⁻¹ by positivity)]
          simp [hlo, hhi, min_eq_left (le_of_not_ge hlo)]
    · simp [hzero s hs t ht (lt_of_not_ge hsz), hsz]
  have hwin := comparableSector_le_window (by omega : 0 < m) (by omega : m < n)
    μ ν e H (measurable_sectorRadialFactor ..) hav
  have hbeta := comparableThreeErrorIntegral_le i j τ c C ε hτ hc hC hε
    (fun q x ↦ ENNReal.ofReal x⁻¹ * H (x,q)) (fun q hq x hx ↦ by
      rw [show (i:ℝ)+j+2 = n by exact_mod_cast hn.symm]
      exact (sectorRadialFactor_div hx.1).le)
  have hcast : ((i:ℝ)+j+2) = n := by exact_mod_cast hn.symm
  rw [hcast] at hbeta
  rw [show n-m-1 = i by omega, show m-1 = j by omega] at hwin
  apply hwin.trans
  apply (mul_le_mul_right hbeta _).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show m-1 = j by omega]
  ring

/-- The central fixed-label estimate in the original uniform ranking law, with both
factorials, the beta mass and the three radial or angular errors made explicit. -/
theorem eventually_betterBaseProb_le_centralBeta :
    ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, m+k=n → 2 ≤ m → 0 < k →
      (k:ℝ) ≤ n/(Real.log n)^4 → ∀ (A B : Matching n), A ≠ B →
      (Fin m ≃ PairMovedWoman A B) →
      betterBaseProb A B ≤ ((((n-1).factorial : ℝ) * (m-1).factorial)⁻¹ *
        (((k-1).factorial : ℝ) * (m-1).factorial / (n-1).factorial)) *
        ((comparableCentralPrefactor n + Real.exp 48 * ((3+88/comparableCentralTolerance n^2)/n)) *
          (1+Real.log (1+(k:ℝ))) + Real.exp 48*(1+(1+Real.log n)/Real.log n)) := by
  filter_upwards [eventually_lintegral_rowIntegrand_decode_le_central,
    eventually_ge_atTop (2 : ℕ)] with n hbulk hn
  intro m k hkm hm hk hcap A B hAB e
  let E : ℝ := (3+88/comparableCentralTolerance n^2)/n
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc : 0 ≤ comparableCentralPrefactor n := (Real.exp_pos _).le
  have hkcast : ((k-1 : ℕ) : ℝ) + 1 = k := by
    exact_mod_cast (show k-1+1=k by omega)
  have hp := comparableSector_threeError_le (k-1) (m-1) (n := n) (m := m)
    (by omega) (by omega) A B e (Real.log n) (comparableCentralPrefactor n) (Real.exp 48) E
    hlog hc (Real.exp_pos _).le hE
  have hzero (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) (hz : (n : ℝ) < s+t) :
      (∫⁻ a, rowIntegrand A B e (decode s t a) ∂angles n m) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    unfold angles
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
      (ae_spouseAngularLaw (by omega : 0 < n)), measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_spouseAngularLaw (by omega : 0 < m))] with a ha hb
    exact rowIntegrand_decode_eq_zero_of_size_lt_sum A B e hs.le ht.le a ha.1 hb.1 ha.2 hb.2 hz
  have hcoarse (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) :
      (∫⁻ a, rowIntegrand A B e (decode s t a) ∂angles n m) ≤
        ENNReal.ofReal (((s+t)^n*s^m)⁻¹ * Real.exp 48 * min 1 s) := by
    exact (lintegral_mono_ae (ae_rowIntegrand_decode_le_coarse (by omega) (by omega) A B e hs ht)).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
  have hh := hp hzero (fun s hs t ht _ ↦ hcoarse s hs t ht) (fun s hs t ht _ _ hshare ↦ by
    apply hbulk m k hkm hcap A B e s t hs ht
    rw [hkcast] at hshare
    calc
      s/(s+t) ≤ ((k : ℝ)*Real.log n)/n := by apply (le_div_iff₀ hnpos).mpr; linarith
      _ = _ := by ring)
  rw [show k-1+(m-1)+1 = n-1 by omega, hkcast] at hh
  rw [betterBaseProb_eq_full_orientation hAB, measureReal_def]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
  rw [ENNReal.toReal_ofReal]
  have hlogk : 0 ≤ Real.log (1 + (k:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
  positivity

end
end StableMatchingRefutation
