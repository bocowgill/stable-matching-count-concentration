module

public import StableMatchingRefutation.TwoMark.IntegrationSector
public import StableMatchingRefutation.TwoMark.InterceptionRank
public import StableMatchingRefutation.TwoMark.BackgroundFiber
public import StableMatchingRefutation.TwoMark.PairSums

/-! # The actual retained pair bound on a typical fixed label -/

@[expose] public section

open MeasureTheory Set StableMarriage Filter
open scoped ENNReal
namespace StableMatchingRefutation

variable {n : ℕ}

private def endpointCap (B : Matching n) : Set (ScoreProfile n) :=
  {x | ((shortCycles (profileOfScores x) B (cutoff n)).card : ℝ) ≤ 3/2 * Real.log (cutoff n)}

private theorem measurableSet_endpointCap (B : Matching n) : MeasurableSet (endpointCap B) :=
  measurable_profileOfScores n (MeasurableSet.of_discrete : MeasurableSet {p : Profile n |
    ((shortCycles p B (cutoff n)).card : ℝ) ≤ 3/2 * Real.log (cutoff n)})

/-- When the forced count is typical, the endpoint cap requires either a rectangle hit
or an atypically small number of common-worker cycles. -/
private theorem ae_capFiber_subset_union (A B : Matching n) (U V : Finset (Fin n))
    (hf : 9/10 * Real.log (cutoff n) ≤ ((forcedShortCycles A B U (cutoff n)).card : ℝ))
    (hL : 0 < Real.log (cutoff n)) :
    ∀ᵐ d ∂jointSpouseScoreLaw A B, d ∈ regularOrientedMarkSector A B U V →
      d ∈ jointMarkedNonblocking A B →
      ∀ᵐ v ∂jointOffSpouseProbabilityLaw d, v ∈ twoMarkEventFiber A B (endpointCap B) d →
        v ∈ (⋃ ij ∈ forcedWorkers A B U (cutoff n) ×ˢ U.image A, offSpouseInterceptor d ij) ∪
          {v | let x := (splitTwoMatchingScores A B).symm (d,v)
               (((shortCycles (profileOfScores x) B (cutoff n)).filter
                 (fun σ ↦ σ.support ⊆ commonMatchingLabels A B)).card : ℝ) <
                 9/10 * Real.log (cutoff n)} := by
  classical
  filter_upwards [ae_jointSpouse_ae_stableScoreProfile A B] with d hd
  intro hC hm
  filter_upwards [hd] with v hv hcap
  let x := (splitTwoMatchingScores A B).symm (d,v)
  obtain ⟨ht,hA,hB⟩ := hv hm
  have he : splitTwoMatchingScores A B x = (d,v) := (splitTwoMatchingScores A B).apply_symm_apply _
  have hCd : (splitTwoMatchingScores A B x).1 ∈ regularOrientedMarkSector A B U V := he ▸ hC
  have hU := ((mem_regularOrientedMarkSector_iff A B U V ht).mp hCd).2.2.1
  have ho (i) : i ∈ U ↔ (profileOfScores x).manRank i (B i) < (profileOfScores x).manRank i (A i) := by
    rw [hU]
    simp [worsePartnerMen,x]
  apply Classical.or_iff_not_imp_left.mpr
  intro hI
  have hcount := forced_add_background_le_of_no_interception (profileOfScores x) A B U (cutoff n)
    ((isStable_profileOfScores_iff ht A).mpr hA) ((isStable_profileOfScores_iff ht B).mpr hB) ho
    (fun i hi j hj _ _ hr ↦ hI (Set.mem_iUnion₂.mpr ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, by
      simpa only [he] using (rankInterception_iff_offSpouseInterceptor A B x ht i j).mp hr⟩))
  rw [backgroundShortCycles_eq_filter_common _ A B _ (commonMatchingLabels A B)
    (fun _ ↦ mem_commonMatchingLabels)] at hcount
  change ((shortCycles (profileOfScores x) B (cutoff n)).card : ℝ) ≤ _ at hcap
  change (((shortCycles (profileOfScores x) B (cutoff n)).filter _).card : ℝ) < _
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcount
  rw [Nat.cast_add] at hcast
  linarith only [hf,hL,hcast,hcap]

/-- A fixed oriented good label gains the sum of the interception and background error
rates before the beta envelope is applied. Both original retention tests are preserved. -/
theorem eventually_retained_good_fixed_orientation_le :
    ∀ᶠ n : ℕ in atTop, ∀ (u v : ℕ) (A B : Matching n) (U V : Finset (Fin n))
      (_hor : LabeledPairOrientation A B U V), ValidPairSizes n (u,v) → RegularIncSizes n (u,v) →
      U.card = u → V.card = v →
      9/10 * Real.log (cutoff n) ≤ ((forcedShortCycles A B U (cutoff n)).card : ℝ) →
      ((forcedWorkers A B U (cutoff n)).card : ℝ) ≤ (logSize n)^2 →
      continuousScoreLaw n (scoreFixedOrientationPairEvent (@retainedPairTest n) ((A,B),U,V)) ≤
        ENNReal.ofReal (768/(logSize n)^2 + 380/Real.log (cutoff n)) *
          ENNReal.ofReal (labeledStablePairMassBound n u v) := by
  classical
  filter_upwards [eventually_jointSpouse_interceptor_union_le, eventually_jointSpouse_commonCycleCount_tail,
    tendsto_cutoff_atTop.eventually_gt_atTop 1] with n hI hB hL'
  intro u v A B U V hor hs hreg hu hv hf hH
  have hL : 0 < Real.log (cutoff n) := Real.log_pos (by exact_mod_cast hL')
  have hsupp : (commonMatchingLabels A B)ᶜ = U ∪ V := by
    rw [hor.union_support]
    ext i
    simp only [Finset.mem_compl, mem_commonMatchingLabels, Equiv.Perm.mem_support,
      relativeMenPermutation, Equiv.trans_apply]
    exact not_congr B.symm_apply_eq.symm
  have hnon : ((commonMatchingLabels A B)ᶜ.card : ℝ) ≤ 2*n/logSize n^6 := by
    rw [hsupp, Finset.card_union_of_disjoint hor.disjoint, Nat.cast_add, hu, hv]
    have hu' := hreg.2.2.1
    have hv' := hreg.2.2.2
    change (u : ℝ) ≤ n / logSize n^6 at hu'
    change (v : ℝ) ≤ n / logSize n^6 at hv'
    exact (add_le_add hu' hv').trans_eq (by ring)
  have hJ : ((U.image A).card : ℝ) ≤ n/logSize n^6 := by
    rw [Finset.card_image_of_injective _ A.injective, hu]
    exact hreg.2.2.1
  refine scoreFixedOrientationPairEvent_le_of_twoMarkFiber A B U V hs hor hu hv
    (measurableSet_endpointCap B) ?_ ENNReal.ofReal_ne_top ?_
  · rintro x ⟨ha,hb⟩
    exact ⟨(Finset.mem_filter.mp ha).2.1,(Finset.mem_filter.mp hb).2.1,(Finset.mem_filter.mp hb).2.2⟩
  · filter_upwards [hI A B hnon, hB A B hnon, ae_capFiber_subset_union A B U V hf hL]
      with d hdI hdB hcover
    intro hC hm _
    have hregB : JointRightRegular d := by
      obtain ⟨_,hr,_,_⟩ := hC
      simpa only [markRegularAt, JointRightRegular, jointRightTotal, Equiv.sum_comp] using hr
    refine (measure_mono_ae (hcover hC hm)).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (hdI hC.1 hC.2.1 _ _ hH hJ) (hdB hm hregB)).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]

end StableMatchingRefutation
