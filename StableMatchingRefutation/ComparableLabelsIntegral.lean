module

public import StableMatchingRefutation.ComparableLabels
public import StableMatchingRefutation.TwoMark.PairDensity

/-! # Exact fixed-orientation density for Lennon's comparable-pair sector

On this orientation all marked cells automatically pass both blocking tests.
Only cells unmatched in both matchings appear in the product in (3.1.10).
-/

@[expose] public section

open MeasureTheory Set StableMarriage
open scoped ENNReal

namespace StableMatchingRefutation
noncomputable section
variable {n : ℕ}

/-- With distinct labels, the count's raw-score event is exactly the all-left male sector. -/
theorem betterBaseScoreEvent_eq_full_orientation {μ ν : Matching n} (h : μ ≠ ν) :
    betterBaseScoreEvent μ ν = twoStableOrientationEvent μ ν Finset.univ Finset.univ := by
  ext x
  simp [betterBaseScoreEvent, twoStableOrientationEvent, jointSpouseOrientation, h]

theorem betterBaseProb_eq_full_orientation {μ ν : Matching n} (h : μ ≠ ν) :
    betterBaseProb μ ν = (continuousScoreLaw n).real
      (twoStableOrientationEvent μ ν Finset.univ Finset.univ) := by
  rw [betterBaseProb_eq_score, betterBaseScoreEvent_eq_full_orientation h]

/-- The moved-set cardinality passed to the one-orientation upper kernel is exactly its label. -/
theorem pairOrientedMovedMen_extend (μ : Matching n) (S : Finset (Fin n)) (d : derangements S) :
    pairOrientedMovedMen μ (μ * d.val.ofSubtype) Finset.univ = S := by
  refine Eq.trans ?_ (support_extend_derangement S d)
  ext i
  simp [pairOrientedMovedMen, Equiv.Perm.mem_support, Equiv.Perm.mul_apply, eq_comm]

private theorem orientation_orders {μ ν : Matching n} {d : JointSpouseScores μ ν}
    (h : d ∈ jointSpouseOrientation Finset.univ Finset.univ) :
    (∀ i, jointManSpouseScoreLeft d i ≤ jointManSpouseScoreRight d i) ∧
    (∀ j, jointWomanSpouseScoreRight d j ≤ jointWomanSpouseScoreLeft d j) := by
  simpa [jointSpouseOrientation] using h

/-- On the one-sided orientation a left spouse cell cannot block the right matching
because of the woman; a right spouse cell cannot block the left because of the man. -/
theorem full_orientation_subset_marked (μ ν : Matching n) :
    jointSpouseOrientation Finset.univ Finset.univ ⊆ jointMarkedNonblocking μ ν := by
  intro d hd q
  obtain ⟨hm, hw⟩ := orientation_orders hd
  rcases q with ⟨⟨i,j⟩,h|h⟩
  · change μ i = j at h
    subst j
    have hfst : (d ⟨(i, μ i), Or.inl rfl⟩).1 = jointManSpouseScoreLeft d i := rfl
    have hsnd : (d ⟨(i, μ i), Or.inl rfl⟩).2 = jointWomanSpouseScoreLeft d (μ i) := by
      simp [jointWomanSpouseScoreLeft]
    simp only [jointNonblockingCellAt, jointNonblockingScoreCell, nonblockingScoreCell,
      mem_inter_iff, mem_compl_iff, mem_prod, mem_Iio]
    exact ⟨fun h ↦ (not_lt_of_ge hfst.ge) h.1, fun h ↦
      (not_lt_of_ge ((hw (μ i)).trans hsnd.ge)) h.2⟩
  · change ν i = j at h
    subst j
    have hfst : (d ⟨(i, ν i), Or.inr rfl⟩).1 = jointManSpouseScoreRight d i := rfl
    simp only [jointNonblockingCellAt, jointNonblockingScoreCell, nonblockingScoreCell,
      mem_inter_iff, mem_compl_iff, mem_prod, mem_Iio]
    exact ⟨fun h ↦ (not_lt_of_ge ((hm i).trans hfst.ge)) h.1, fun h ↦
      (not_lt_of_ge hfst.ge) h.1⟩

/-- The union area removed by the two blocking rectangles on the all-left orientation. -/
def comparableCellArea {μ ν : Matching n} (d : JointSpouseScores μ ν)
    (i j : Fin n) : ℝ :=
  jointManSpouseScoreLeft d i * jointWomanSpouseScoreLeft d j +
    (jointManSpouseScoreRight d i - jointManSpouseScoreLeft d i) * jointWomanSpouseScoreRight d j

def comparableCellProduct {μ ν : Matching n} (d : JointSpouseScores μ ν) : ℝ≥0∞ :=
  ∏ q : JointOffSpouseIndex μ ν, (1 - ENNReal.ofReal (comparableCellArea d q.val.1 q.val.2))

/-- Exact spouse-score integral; no exponential envelope and no extra marked-cell indicator. -/
theorem measure_full_orientation_eq_cell_product (μ ν : Matching n) :
    continuousScoreLaw n (twoStableOrientationEvent μ ν Finset.univ Finset.univ) =
      ∫⁻ d in jointSpouseOrientation Finset.univ Finset.univ,
        comparableCellProduct d ∂jointSpouseScoreLaw μ ν := by
  let C := jointSpouseOrientation (μ := μ) (ν := ν) Finset.univ Finset.univ
  have hC : MeasurableSet C := measurableSet_jointSpouseOrientation μ ν _ _
  have hi := continuousScoreLaw_lintegral_twoStable μ ν hC (f := fun _ ↦ 1) measurable_const
  rw [inter_eq_left.mpr (full_orientation_subset_marked μ ν)] at hi
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ,
    ← jointOffSpouseScoreLaw_restrict_nonblocking, jointOffSpouseScoreLaw_nonblocking] at hi
  refine hi.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hC, ae_restrict_of_ae (ae_jointSpouseThresholdsUnit μ ν)]
    with d hdo hunit
  obtain ⟨hm, hw⟩ := orientation_orders hdo
  apply Finset.prod_congr rfl
  intro q _
  obtain ⟨⟨i,j⟩,hq⟩ := q
  exact (unitScorePairLaw_jointNonblocking_of_le (hunit.1 i).1 (hunit.1 i).2
    (hunit.2 j).1 (hunit.2 j).2 (hm i)).trans (by rw [max_eq_left (hw j)]; rfl)

/-- The exact fixed-label mass used in the comparable-pair sum. -/
theorem betterBaseProb_eq_cell_product {μ ν : Matching n} (h : μ ≠ ν) :
    betterBaseProb μ ν =
      (∫⁻ d in jointSpouseOrientation Finset.univ Finset.univ,
        comparableCellProduct d ∂jointSpouseScoreLaw μ ν).toReal := by
  rw [betterBaseProb_eq_full_orientation h, Measure.real, measure_full_orientation_eq_cell_product]

end
end StableMatchingRefutation
