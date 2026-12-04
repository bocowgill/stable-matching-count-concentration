module

public import StableMatchingRefutation.TwoMark.PairPerSizeBounds

/-! # A small exceptional fraction plus a uniform bound for other labels -/

@[expose] public section

open MeasureTheory Set StableMarriage Filter
open scoped ENNReal
namespace StableMatchingRefutation

variable {n : ℕ}

/-- Exceptional cycle types cost their uniform label fraction times the beta envelope.
For all other cycle types the uniform saving multiplies the same beta envelope. -/
theorem scorePairSizeMass_toReal_le_good_bad
    {R : ScoreProfile n → Matching n → Matching n → Prop}
    (hR : ∀ μ ν, MeasurableSet {x | R x μ ν}) {u v : ℕ}
    (hs : ValidPairSizes n (u,v)) (bad : Multiset ℕ → Prop)
    {b f : ℝ} (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hfrac : orientationCycleTypeFraction u bad ≤ ENNReal.ofReal f)
    (hgood : ∀ (A B : Matching n) (U V : Finset (Fin n)) (hor : LabeledPairOrientation A B U V),
      U.card = u → V.card = v → ¬ bad hor.leftPerm.cycleType →
      continuousScoreLaw n (scoreFixedOrientationPairEvent R ((A,B),U,V)) ≤
        ENNReal.ofReal b * ENNReal.ofReal (labeledStablePairMassBound n u v)) :
    (scorePairSizeMass R (u,v)).toReal ≤
      (b + f) * (Real.exp 72 * (1 + Real.log n) * sizeKernel n u v) := by
  classical
  let S := labeledOrientationBin n (u,v) (fun _ ↦ True) (fun _ ↦ True)
  let T := labeledOrientationBin n (u,v) bad (fun _ ↦ True)
  let F (z : LabeledMatchingOrientation n) := continuousScoreLaw n (scoreFixedOrientationPairEvent R z)
  let M := ENNReal.ofReal (labeledStablePairMassBound n u v)
  let N := (n.factorial : ℝ≥0∞)^2 / (n-u-v).factorial
  have hS : (S.card : ℝ≥0∞) ≤ N := by
    dsimp only [S]
    rw [card_labeledOrientationBin]
    exact card_labeledOrientationPairs_unrestricted_le hs.2.2
  have hT : (T.card : ℝ≥0∞) ≤ N * ENNReal.ofReal f := by
    dsimp only [T]
    rw [card_labeledOrientationBin]
    have h := card_labeledOrientationPairs_le_cycleTypeFractions hs.2.2 bad (fun _ ↦ True)
    rw [orientationCycleTypeFraction_true, mul_one] at h
    exact h.trans (mul_le_mul_right hfrac _)
  have hg (z) (hz : z ∈ S) (ht : z ∉ T) : F z ≤ ENNReal.ofReal b * M := by
    obtain ⟨hor,hu,hv,_,_⟩ := mem_labeledOrientationBin.mp hz
    exact hgood _ _ _ _ hor hu hv (fun hh ↦ ht (mem_labeledOrientationBin.mpr
      ⟨hor,hu,hv,hh,trivial⟩))
  have hbad (z) (hz : z ∈ S) : F z ≤ M := by
    obtain ⟨hor,hu,hv,_,_⟩ := mem_labeledOrientationBin.mp hz
    apply measure_stablePairSector_le_labeledStablePairMassBound hs hor hu hv
    exact Eventually.of_forall fun _ hx ↦
      ⟨(scoreFixedOrientationPairEvent_data hx).1, (scoreFixedOrientationPairEvent_data hx).2.1,
        (scoreFixedOrientationPairEvent_data hx).2.2.1⟩
  apply scorePairSizeMass_toReal_le_of_envelope hs (add_nonneg hb hf)
  rw [scorePairSizeMass_eq_sum_labeled hR (u,v) (fun _ ↦ True) (fun _ ↦ True)
    (fun _ _ ↦ Eventually.of_forall fun _ _ ↦ ⟨trivial,trivial⟩)]
  change ∑ z ∈ S, F z ≤ ENNReal.ofReal (b+f) * (N*M)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z ↦ z ∈ T)]
  have h₁ : ∑ z ∈ S.filter (· ∈ T), F z ≤ (T.card : ℝ≥0∞) * M := calc
    _ ≤ ∑ _ ∈ S.filter (· ∈ T), M := Finset.sum_le_sum fun z hz ↦ hbad z (Finset.mem_filter.mp hz).1
    _ ≤ ∑ _ ∈ T, M := Finset.sum_le_sum_of_subset (fun z hz ↦ (Finset.mem_filter.mp hz).2)
    _ = _ := by simp
  have h₂ : ∑ z ∈ S.filter (fun z ↦ z ∉ T), F z ≤ (S.card : ℝ≥0∞) * (ENNReal.ofReal b * M) := calc
    _ ≤ ∑ _ ∈ S.filter (fun z ↦ z ∉ T), ENNReal.ofReal b * M :=
      Finset.sum_le_sum fun z hz ↦ hg z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
    _ ≤ ∑ _ ∈ S, ENNReal.ofReal b * M := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by simp
  refine (add_le_add (h₁.trans (mul_le_mul_left hT _)) (h₂.trans (mul_le_mul_left hS _))).trans_eq ?_
  rw [ENNReal.ofReal_add hb hf, add_mul]
  ac_rfl

end StableMatchingRefutation
