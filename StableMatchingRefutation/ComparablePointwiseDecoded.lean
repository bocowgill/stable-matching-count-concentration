module

public import StableMatchingRefutation.ComparablePointwiseCoarse
public import StableMatchingRefutation.ComparablePolarRows

/-! # The coarse two-radius density bound on all physical angle pairs -/

@[expose] public section
open MeasureTheory Set StableMarriage
open scoped ENNReal BigOperators
namespace StableMatchingRefutation.ComparablePolar
noncomputable section

private theorem coarse_phi_pow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    pairLaplace x ^ k ≤ (x^k)⁻¹ := by
  have hp : pairLaplace x ≤ x⁻¹ := by
    rw [pairLaplace_of_pos hx, ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hx.le
  simpa using pow_le_pow_left₀ (pairLaplace_nonneg _) hp k

private theorem coarse_phi_damped {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    pairLaplace x^k ≤ (x^k)⁻¹ * min 1 x := by
  let v := 1-Real.exp (-x)
  have hv : 0 ≤ v := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hv1 : v ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hvx : v ≤ x := by dsimp [v]; linarith only [Real.add_one_le_exp (-x)]
  have hpow : v^k ≤ min 1 x := le_min (pow_le_one₀ hv hv1)
    ((show v^k ≤ v by simpa using pow_le_pow_of_le_one hv hv1 hk).trans hvx)
  rw [pairLaplace_of_pos hx, div_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The cube mask keeps the actual upper spouse coordinates; angles outside this
mask contribute zero. No coordinate cap or angular concentration is used. -/
theorem rowIntegrand_decode_le_coarse {n m : ℕ} (μ ν : Matching n)
    (e : Fin m ≃ PairMovedWoman μ ν) (hm : 0 < m) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (a : Vec n × Vec m) (hp : ∀ i, 0 ≤ a.1 i) (hq : ∀ j, 0 ≤ a.2 j)
    (hp1 : ∑ i, a.1 i = 1) (hq1 : ∑ j, a.2 j = 1) :
    rowIntegrand μ ν e (decode ξ η a) ≤
      ENNReal.ofReal ((((ξ+η)^n*ξ^m)⁻¹) * Real.exp 48 * min 1 ξ) := by
  let w (j : Fin n) := ξ * a.1 j
  let z (j : PairMovedWoman μ ν) := η * a.2 (e.symm j)
  have hmoved : Fintype.card (PairMovedMan μ ν) = m := by
    let E : PairMovedMan μ ν ≃ PairMovedWoman μ ν := μ.subtypeEquiv (fun i ↦ by
      change μ i ≠ ν i ↔ μ.symm (μ i) ≠ ν.symm (μ i)
      rw [μ.symm_apply_apply]
      exact not_congr (eq_comm.trans ν.eq_symm_apply.symm))
    simpa using Fintype.card_congr (E.trans e.symm)
  have hsz : (∑ j, z j) = η := by
    rw [show (∑ j, z j) = ∑ i, η * a.2 i from e.symm.sum_comp (fun i ↦ η*a.2 i)]
    rw [← Finset.mul_sum, hq1, mul_one]
  have hsw : (∑ j, w j) = ξ := by simp only [w, ← Finset.mul_sum,hp1,mul_one]
  unfold rowIntegrand gapIntegrand
  by_cases hcut : decode ξ η a ∈ gapCut ((fun j : PairMovedWoman μ ν ↦ j.val) ∘ e)
  · rw [Set.indicator_of_mem hcut]
    have hu (j : PairMovedWoman μ ν) : w j.val + z j ≤ 1 := by
      have h := hcut.2 (e.symm j)
      change ξ*a.1 (e (e.symm j)).val + η*a.2 (e.symm j) ≤ 1 at h
      simpa only [e.apply_symm_apply] using h
    have h := comparableGapRowProduct_le_coarse μ ν w z
      (fun j ↦ ⟨mul_nonneg hξ.le (hp j), hcut.1 j⟩) (fun j ↦ mul_nonneg hη.le (hq _)) hu
    rw [hsw,hsz,hmoved] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (Real.exp 48 * ((ξ+η)^n)⁻¹) * ((ξ^m)⁻¹ * min 1 ξ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (coarse_phi_pow (add_pos hξ hη) n) (Real.exp_pos _).le)
          (coarse_phi_damped hξ hm) (pow_nonneg (pairLaplace_nonneg _) _)
          (mul_nonneg (Real.exp_pos _).le (by positivity))
      _ = _ := by rw [mul_inv_rev]; ring
  · rw [Set.indicator_of_notMem hcut]
    exact zero_le

/-- At fixed positive radii the pointwise bound holds almost surely for the entire
two-angle product law, so it can be integrated over any angular exception. -/
theorem ae_rowIntegrand_decode_le_coarse {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    ∀ᵐ a ∂angles n m, rowIntegrand μ ν e (decode ξ η a) ≤
      ENNReal.ofReal ((((ξ+η)^n*ξ^m)⁻¹) * Real.exp 48 * min 1 ξ) := by
  unfold angles
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_spouseAngularLaw hn),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_spouseAngularLaw hm)] with a ha hb
  exact rowIntegrand_decode_le_coarse μ ν e hm hξ hη a ha.1 hb.1 ha.2 hb.2

end
end StableMatchingRefutation.ComparablePolar
