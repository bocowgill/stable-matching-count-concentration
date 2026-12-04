module

public import StableMatchingRefutation.ComparableSizeFixed
public import StableMatchingRefutation.ComparableCentralPrefactor
public import StableMatchingRefutation.ComparablePolarGeometry
public import StableMatchingRefutation.ComparableSectorScale

/-! # Assemble the comparable-pair upper bound on the original finite market -/

@[expose] public section
open StableMarriage Filter Finset
open scoped Topology
namespace StableMatchingRefutation

noncomputable def centralAngularError (n : ℕ) : ℝ :=
  (3 + 88 / comparableCentralTolerance n ^ 2) / n

/-- A fixed, moved support may be enumerated on the women's side without
any assumption on the cycle type or on the preferences. -/
theorem exists_movedWomen_enumeration {n m : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ (univ : Finset (Fin n)).powersetCard m) (d : derangements S) (hm : 0 < m) :
    (1 : Matching n) ≠ d.val.ofSubtype ∧ Nonempty (Fin m ≃ PairMovedWoman 1 d.val.ofSubtype) := by
  classical
  have hs : (pairOrientedMovedMen (1 : Matching n) d.val.ofSubtype univ).card = m := by
    simpa only [one_mul,(mem_powersetCard.mp hS).2] using
      congrArg Finset.card (pairOrientedMovedMen_extend (1 : Matching n) S d)
  have hne : (1 : Matching n) ≠ d.val.ofSubtype := by
    intro h
    rw [← h] at hs
    simp [pairOrientedMovedMen] at hs
    omega
  refine ⟨hne, ⟨Fintype.equivOfCardEq ?_⟩⟩
  rw [Fintype.card_fin, ← Fintype.card_congr (ComparablePolar.movedMenEquivWomen 1 d.val.ofSubtype)]
  rw [← hs, pairOrientedMovedMen, Fintype.card_subtype]

/-- This version takes the explicit central, fixed-label inequality, including
the paper's factorials. Everything outside the central size interval is proved. -/
theorem comparableUpper_of_central_beta (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, m + k = n → 2 ≤ m → 0 < k →
      (k:ℝ) ≤ n/(Real.log n)^4 → ∀ (A B : Matching n), A ≠ B →
      (Fin m ≃ PairMovedWoman A B) →
      betterBaseProb A B ≤ ((((n-1).factorial : ℝ) * (m-1).factorial)⁻¹ *
        (((k-1).factorial : ℝ) * (m-1).factorial / (n-1).factorial)) *
        ((comparableCentralPrefactor n+C*centralAngularError n)*(1+Real.log (1+(k:ℝ))) +
          C*(1+(1+Real.log n)/Real.log n))) :
    ComparableUpper := by
  obtain ⟨ha,hb⟩ := tendsto_sector_coefficients tendsto_comparableCentralPrefactor
    (show Tendsto centralAngularError atTop (𝓝 0) from tendsto_comparableCentralAngleException) C
  have hc n : 0 ≤ comparableCentralPrefactor n := (Real.exp_pos _).le
  have he (n : ℕ) : 0 ≤ centralAngularError n := by unfold centralAngularError; positivity
  apply comparableUpper_of_polylog_fixedLabel ha hb
  · exact .of_forall fun n ↦ ⟨add_nonneg (hc n) (mul_nonneg hC (he n)),
      add_nonneg (mul_nonneg (by norm_num) (add_nonneg (hc n) (mul_nonneg hC (he n)))) (by positivity)⟩
  · have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
    filter_upwards [hs,hlog] with n h hn
    intro m hm hmn _ hcap S hS d
    have hm₂ := (mem_Icc.mp hm).1
    obtain ⟨hne,⟨e⟩⟩ := exists_movedWomen_enumeration hS d (by omega)
    have hh := h m (n-m) (by omega) hm₂ (by omega) hcap 1 _ hne e
    exact comparable_sector_scale (by omega : m + (n-m) = n) (by omega) (by omega)
      (hc n) hC (he n) hn hh

end StableMatchingRefutation
