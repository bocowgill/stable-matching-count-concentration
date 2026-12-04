module

public import StableMatchingRefutation.TwoMark.PairSums
public import StableMatchingRefutation.TwoMark.PairForced
public import StableMatchingRefutation.TwoMark.IntegrationLabels
public import StableMatchingRefutation.TwoMark.IntegrationCap
public import StableMatchingRefutation.SingleMark.Fiber
public import StableMatchingRefutation.PairPermutationOrientation

/-! # Summing the two-mark saving on retained incomparable stable pairs -/

@[expose] public section

open Filter MeasureTheory StableMarriage StableMatchingRefutation.PairPermutation
open scoped ENNReal Topology

namespace StableMatchingRefutation

/-- The uniform good-label cap estimate plus the cost of exceptional cycle types. -/
noncomputable def regularCapSaving (n : ℕ) : ℝ :=
  (768 / (logSize n)^2 + 380 / Real.log (cutoff n : ℝ)) + badLabelBound (cutoff n)

theorem regularCapSaving_nonneg (n : ℕ) : 0 ≤ regularCapSaving n := by
  have := Real.log_natCast_nonneg (cutoff n)
  unfold regularCapSaving badLabelBound
  positivity

theorem tendsto_regularCapSaving : Tendsto regularCapSaving atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto logSize atTop atTop := Real.tendsto_log_atTop.comp hnat
  have hlogL : Tendsto (fun n ↦ Real.log (cutoff n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (hnat.comp tendsto_cutoff_atTop)
  have ha : Tendsto (fun n ↦ 768 / (logSize n)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog)
  have hb : Tendsto (fun n ↦ 380 / Real.log (cutoff n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogL
  unfold regularCapSaving
  simpa only [add_zero, Function.comp_def] using
    (ha.add hb).add (tendsto_badLabelBound.comp tendsto_cutoff_atTop)

theorem forcedCycle_bounds_of_not_bad {n : ℕ} {A B : Matching n} {U V : Finset (Fin n)}
    (hor : LabeledPairOrientation A B U V)
    (hg : ¬ BadLabelType (cutoff n) hor.leftPerm.cycleType) :
    (9/10 : ℝ) * Real.log (cutoff n : ℝ) ≤ (forcedShortCycles A B U (cutoff n)).card ∧
      ((forcedWorkers A B U (cutoff n)).card : ℝ) ≤ (logSize n)^2 := by
  classical
  have h := not_not.mp (mt (badLabelType_iff_not_goodLabelType _ _).mpr hg)
  rw [forcedShortCycles_card A B U _ hor.preserves_left,
    forcedWorkers_card A B U _ hor.preserves_left]
  have hL : (cutoff n : ℝ) ≤ logSize n := Nat.floor_le (Real.log_natCast_nonneg n)
  have hpow : ((cutoff n : ℝ))^2 ≤ (logSize n)^2 := by gcongr
  exact ⟨h.1, (by exact_mod_cast h.2 : ((((hor.leftPerm.cycleType.filter
    (· ≤ cutoff n)).sum : ℕ) : ℝ)) ≤ (cutoff n : ℝ)^2).trans hpow⟩

/-- The retained bin gains the sum of the good-label saving and the bad-label fraction. -/
theorem retained_regular_bin_le_of_good_labels {n u v : ℕ}
    (hs : ValidPairSizes n (u,v)) (hr : RegularIncSizes n (u,v))
    (hL : 2 ≤ cutoff n) (hlog : 20 ≤ Real.log (cutoff n : ℝ))
    (hg : ∀ (A B : Matching n) (U V : Finset (Fin n)) (_hor : LabeledPairOrientation A B U V),
      U.card = u → V.card = v →
      (9/10 : ℝ) * Real.log (cutoff n : ℝ) ≤ (forcedShortCycles A B U (cutoff n)).card →
      ((forcedWorkers A B U (cutoff n)).card : ℝ) ≤ (logSize n)^2 →
      continuousScoreLaw n (scoreFixedOrientationPairEvent retainedPairTest ((A,B),U,V)) ≤
        ENNReal.ofReal (768/(logSize n)^2 + 380/Real.log (cutoff n : ℝ)) *
          ENNReal.ofReal (labeledStablePairMassBound n u v)) :
    (scorePairSizeMass (@retainedPairTest n) (u,v)).toReal ≤
      regularCapSaving n * (Real.exp 72 * (1 + Real.log n) * sizeKernel n u v) := by
  have hl := Real.log_natCast_nonneg (cutoff n)
  apply scorePairSizeMass_toReal_le_good_bad measurableSet_retainedPairTest hs
    (BadLabelType (cutoff n)) (by positivity) (by unfold badLabelBound; positivity)
    (badLabelType_fraction_ennreal hL hr.1 hlog)
  intro A B U V hor hu hv hgood
  obtain ⟨hc,hw⟩ := forcedCycle_bounds_of_not_bad hor hgood
  exact hg A B U V hor hu hv hc hw

/-- The regular-bin cap saving holds for the original retained events. -/
theorem eventually_retained_regular_bin_le :
    ∀ᶠ n in atTop, ∀ s, ValidPairSizes n s → RegularIncSizes n s →
      (scorePairSizeMass (@retainedPairTest n) s).toReal ≤
        regularCapSaving n * (Real.exp 72 * (1 + Real.log n) * sizeKernel n s.1 s.2) := by
  have hlog : Tendsto (fun n ↦ Real.log (cutoff n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_cutoff_atTop)
  filter_upwards [eventually_retained_good_fixed_orientation_le,
    tendsto_cutoff_atTop.eventually_ge_atTop 2, hlog.eventually_ge_atTop 20] with n hg hL hl
  rintro ⟨u,v⟩ hs hr
  exact retained_regular_bin_le_of_good_labels hs hr hL hl
    (fun A B U V hor ↦ hg u v A B U V hor hs hr)

/-- The normalized total mass of retained ordered incomparable pairs vanishes. -/
theorem tendsto_incLabels :
    Tendsto (fun n ↦ (∑ ab : Matching n × Matching n, (continuousScoreLaw n).real
      {x | ab ∈ incLabels x}) / expectedNumStableMatchings n ^ 2) atTop (𝓝 0) :=
  tendsto_incLabels_of_regular_size_saving (Eventually.of_forall regularCapSaving_nonneg)
    tendsto_regularCapSaving eventually_retained_regular_bin_le

/-- Equivalently, the normalized expected retained incomparable count tends to zero. -/
theorem tendsto_integral_incomparableMass :
    Tendsto (fun n ↦ ∫ x, incomparableMass n x ∂continuousScoreLaw n) atTop (𝓝 0) :=
  tendsto_incLabels.congr fun n ↦ (incomparableMass_eq_label_sum n).symm

end StableMatchingRefutation
