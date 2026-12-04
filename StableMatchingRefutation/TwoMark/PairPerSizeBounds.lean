module

public import StableMatchingRefutation.TwoMark.FixedPairBound
public import StableMatchingRefutation.TwoMark.PairMassSums

/-!
# Per-size bounds on the ordered stable-pair mass

The labeled-pair estimate is uniform over the cycle type. Summing it over
one size bin gives the common kernel. Forced-cycle exceptions restrict the
number of labels; background-cycle exceptions instead reduce their probabilities.
-/

@[expose] public section

open Filter MeasureTheory Set StableMarriage
open scoped ENNReal

namespace StableMatchingRefutation

variable {n : ℕ}

private theorem factorialEnvelope_mul_labeledMass {u v : ℕ}
    (hs : ValidPairSizes n (u, v)) :
    ((n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial) *
        ENNReal.ofReal (labeledStablePairMassBound n u v) =
      ENNReal.ofReal (Real.exp 72 * (1 + Real.log n) * sizeKernel n u v) := by
  have he : (n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial =
      ENNReal.ofReal ((n.factorial : ℝ) ^ 2 / (n - u - v).factorial) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [he, ← ENNReal.ofReal_mul (by positivity), labeledStablePairMassBound_mul_factorials hs]

theorem scorePairSizeMass_toReal_le_of_envelope
    {R : ScoreProfile n → Matching n → Matching n → Prop} {u v : ℕ}
    (hs : ValidPairSizes n (u, v)) {a : ℝ} (ha : 0 ≤ a)
    (h : scorePairSizeMass R (u, v) ≤ ENNReal.ofReal a *
      (((n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial) *
        ENNReal.ofReal (labeledStablePairMassBound n u v))) :
    (scorePairSizeMass R (u, v)).toReal ≤
      a * (Real.exp 72 * (1 + Real.log n) * sizeKernel n u v) := by
  rw [factorialEnvelope_mul_labeledMass hs, ← ENNReal.ofReal_mul ha] at h
  have hlog := Real.log_natCast_nonneg n
  have hk : 0 ≤ sizeKernel n u v := by unfold sizeKernel; positivity
  have hn : 0 ≤ a * (Real.exp 72 * (1 + Real.log n) * sizeKernel n u v) := by
    positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hn)

theorem scoreFixedOrientationPairEvent_le_labeledMass
    {R : ScoreProfile n → Matching n → Matching n → Prop} {u v : ℕ}
    (hs : ValidPairSizes n (u, v)) {P T : Multiset ℕ → Prop}
    (z : LabeledOrientationPairs n u v P T) :
    continuousScoreLaw n (scoreFixedOrientationPairEvent R z.val) ≤
      ENNReal.ofReal (labeledStablePairMassBound n u v) := by
  obtain ⟨hor, hu, hv, _, _⟩ := z.property
  apply measure_stablePairSector_le_labeledStablePairMassBound hs hor hu hv
  exact Eventually.of_forall fun _ hx ↦
    ⟨(scoreFixedOrientationPairEvent_data hx).1, (scoreFixedOrientationPairEvent_data hx).2.1,
      (scoreFixedOrientationPairEvent_data hx).2.2.1⟩

/-- The size-bin mass of any measurable subevent is bounded by the unrestricted kernel. -/
theorem scorePairSizeMass_toReal_le_kernel
    {R : ScoreProfile n → Matching n → Matching n → Prop}
    (hR : ∀ μ ν, MeasurableSet {x | R x μ ν}) {s : ℕ × ℕ} (hs : ValidPairSizes n s) :
    (scorePairSizeMass R s).toReal ≤
      Real.exp 72 * (1 + Real.log n) * sizeKernel n s.1 s.2 := by
  rcases s with ⟨u, v⟩
  have h := scorePairSizeMass_le_card_mul hR (u, v) (fun _ ↦ True) (fun _ ↦ True)
    (fun _ _ ↦ Eventually.of_forall fun _ _ ↦ ⟨trivial, trivial⟩)
    (scoreFixedOrientationPairEvent_le_labeledMass hs)
  have hcount := card_labeledOrientationPairs_unrestricted_le hs.2.2
  have hmass := h.trans (mul_le_mul_left hcount _)
  exact (scorePairSizeMass_toReal_le_of_envelope hs (a := 1) zero_le_one
    (by simpa only [ENNReal.ofReal_one, one_mul] using hmass)).trans_eq (one_mul _)

/-- Restricting both cycle types multiplies the size-bin bound by their uniform fractions. -/
theorem scorePairSizeMass_toReal_le_cycleTypeFraction
    {R : ScoreProfile n → Matching n → Matching n → Prop}
    (hR : ∀ μ ν, MeasurableSet {x | R x μ ν}) {s : ℕ × ℕ} (hs : ValidPairSizes n s)
    (P T : Multiset ℕ → Prop)
    (hcycle : ∀ (z : LabeledMatchingOrientation n)
      (h : LabeledPairOrientation z.1.1 z.1.2 z.2.1 z.2.2),
      ∀ᵐ x ∂continuousScoreLaw n, x ∈ scoreFixedOrientationPairEvent R z →
        P h.leftPerm.cycleType ∧ T h.rightPerm.cycleType)
    {a : ℝ} (ha : 0 ≤ a)
    (hfrac : orientationCycleTypeFraction s.1 P * orientationCycleTypeFraction s.2 T ≤
      ENNReal.ofReal a) :
    (scorePairSizeMass R s).toReal ≤
      a * (Real.exp 72 * (1 + Real.log n) * sizeKernel n s.1 s.2) := by
  rcases s with ⟨u, v⟩
  have h := scorePairSizeMass_le_card_mul hR (u, v) P T hcycle
    (scoreFixedOrientationPairEvent_le_labeledMass hs)
  have hcount := card_labeledOrientationPairs_le_cycleTypeFractions hs.2.2 P T
  rw [mul_assoc] at hcount
  apply scorePairSizeMass_toReal_le_of_envelope hs ha
  exact (h.trans (mul_le_mul_left (hcount.trans (mul_le_mul_right hfrac _)) _)).trans_eq
    (by ac_rfl)

end StableMatchingRefutation
