module

public import StableMatchingRefutation.TwoMark.Integration
public import StableMatchingRefutation.TwoMark.Interception
public import StableMatchingRefutation.TwoMark.FixedPairBound
public import StableMatchingRefutation.TwoMark.PairMassSums

/-! # From normalized fibers to a fixed labeled envelope -/

@[expose] public section

open MeasureTheory Set StableMarriage Filter
open scoped ENNReal

namespace StableMatchingRefutation

variable {n : ℕ} (μ ν : Matching n) (U V : Finset (Fin n))

/-- The exact marked sector: both regularity tests and both labeled orientations. -/
def regularOrientedMarkSector : Set (JointSpouseScores μ ν) :=
  {d | markRegularAt (jointManSpouseScoreLeft d) (jointWomanSpouseScoreLeft d) ∧
    markRegularAt (jointManSpouseScoreRight d) (jointWomanSpouseScoreRight d) ∧
    (∀ i, i ∈ U ↔ jointManSpouseScoreRight d i < jointManSpouseScoreLeft d i) ∧
    (∀ i, i ∈ V ↔ jointManSpouseScoreLeft d i < jointManSpouseScoreRight d i)}

private theorem measurableSet_markRegularAt {Ω : Type*} [MeasurableSpace Ω]
    (x y : Ω → Fin n → ℝ) (hx : ∀ i, Measurable (fun d ↦ x d i))
    (hy : ∀ j, Measurable (fun d ↦ y d j)) : MeasurableSet {d | markRegularAt (x d) (y d)} := by
  have hY : Measurable (fun d ↦ ∑ j, y d j) := Finset.measurable_sum _ fun j _ ↦ hy j
  simp only [markRegularAt, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_le measurable_const hY).inter
    ((MeasurableSet.iInter fun i ↦ measurableSet_le (hx i) (measurable_const.div hY)).inter
      (MeasurableSet.iInter fun j ↦ measurableSet_le ((hy j).div hY) measurable_const))

theorem measurableSet_regularOrientedMarkSector : MeasurableSet (regularOrientedMarkSector μ ν U V) := by
  have hL (i : Fin n) : Measurable (fun d : JointSpouseScores μ ν ↦ jointManSpouseScoreLeft d i) :=
    measurable_fst.comp (measurable_pi_apply _)
  have hR (i : Fin n) : Measurable (fun d : JointSpouseScores μ ν ↦ jointManSpouseScoreRight d i) :=
    measurable_fst.comp (measurable_pi_apply _)
  have he {a b : JointSpouseScores μ ν → ℝ} (p : Prop) (ha : Measurable a) (hb : Measurable b) :
      MeasurableSet {d | p ↔ a d < b d} := by
    by_cases h : p
    · simpa only [h, true_iff] using measurableSet_lt ha hb
    · simpa only [h, false_iff, Set.compl_ofPred] using (measurableSet_lt ha hb).compl
  simp only [regularOrientedMarkSector, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_markRegularAt _ _ hL (fun j ↦ measurable_snd.comp (measurable_pi_apply _))).inter
    ((measurableSet_markRegularAt _ _ hR (fun j ↦ measurable_snd.comp (measurable_pi_apply _))).inter
      ((MeasurableSet.iInter fun i ↦ he _ (hR i) (hL i)).inter
        (MeasurableSet.iInter fun i ↦ he _ (hL i) (hR i))))

theorem mem_regularOrientedMarkSector_iff {x : ScoreProfile n}
    (hx : ∀ row, Function.Injective (x row)) :
    (splitTwoMatchingScores μ ν x).1 ∈ regularOrientedMarkSector μ ν U V ↔
      Regular x μ ∧ Regular x ν ∧ U = worsePartnerMen (profileOfScores x) μ ν ∧
        V = worsePartnerMen (profileOfScores x) ν μ := by
  simp only [regularOrientedMarkSector, mem_ofPred_eq, markRegularAt_left_iff,
    markRegularAt_right_iff, jointManSpouseScoreLeft_split, jointManSpouseScoreRight_split,
    Finset.ext_iff, mem_worsePartnerMen_iff_score_lt hx, maleSpouseScore]

/-- A fiberwise cap bound multiplies the unrestricted fixed-label beta envelope.
The selected event only has to imply the two regularity tests and the tested cap. -/
theorem scoreFixedOrientationPairEvent_le_of_twoMarkFiber
    {R : ScoreProfile n → Matching n → Matching n → Prop}
    {u v : ℕ} (h : ValidPairSizes n (u,v)) (hUV : LabeledPairOrientation μ ν U V)
    (hu : U.card = u) (hv : V.card = v)
    {E : Set (ScoreProfile n)} (hE : MeasurableSet E)
    (hret : ∀ x, R x μ ν → Regular x μ ∧ Regular x ν ∧ x ∈ E)
    {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hcap : ∀ᵐ d ∂jointSpouseScoreLaw μ ν, d ∈ regularOrientedMarkSector μ ν U V →
      d ∈ jointMarkedNonblocking μ ν →
      jointOffSpouseScoreLaw μ ν (jointOffSpouseNonblocking d) ≠ 0 →
      jointOffSpouseProbabilityLaw d (twoMarkEventFiber μ ν E d) ≤ b) :
    continuousScoreLaw n (scoreFixedOrientationPairEvent R ((μ,ν),U,V)) ≤
      b * ENNReal.ofReal (labeledStablePairMassBound n u v) := by
  let C := regularOrientedMarkSector μ ν U V
  have hsub : continuousScoreLaw n (scoreFixedOrientationPairEvent R ((μ,ν),U,V)) ≤
      continuousScoreLaw n (E ∩ twoMarkStableSector μ ν C) := by
    apply measure_mono_ae
    filter_upwards [ae_injective_rows n] with x hx hpair
    obtain ⟨hμ,hν,hU,hV⟩ := scoreFixedOrientationPairEvent_data hpair
    obtain ⟨hrμ,hrν,he⟩ := hret x hpair.1.2.2.2
    exact ⟨he,hμ,hν,(mem_regularOrientedMarkSector_iff μ ν U V hx).2 ⟨hrμ,hrν,hU,hV⟩⟩
  refine (hsub.trans (measure_twoMarkStableSector_inter_event_le μ ν
    (measurableSet_regularOrientedMarkSector μ ν U V) hE hb hcap)).trans (mul_le_mul_right ?_ _)
  apply measure_stablePairSector_le_labeledStablePairMassBound h hUV hu hv
  filter_upwards [ae_injective_rows n] with x hx hsect
  exact ⟨hsect.1,hsect.2.1,((mem_regularOrientedMarkSector_iff μ ν U V hx).1 hsect.2.2).2.2.1⟩

end StableMatchingRefutation
