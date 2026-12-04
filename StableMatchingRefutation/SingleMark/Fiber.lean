module

public import StableMatchingRefutation.Marking
public import StableMatchingRefutation.SingleMark.Arcs
public import StableMatchingRefutation.SingleMark.Outcomes
public import StableMatchingRefutation.SingleMark.CycleTail

/-! # Identifying the capped count on the score fiber

Score and cycle arguments adapted from the private LennonPittel development at 74c5030b. -/

@[expose] public section
open Function Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped Topology BigOperators ENNReal
namespace StableMatchingRefutation
theorem firstEligible_iff_isSuccessor {n : ℕ} (p : Profile n) (A : Matching n) (i w : Fin n) :
    FirstEligible p A i w ↔ IsSuccessor p A i w := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,h₂⟩, fun k hk ↦ le_of_not_gt fun hl ↦ h₃ k hk.1 hl hk.2⟩
  · intro h
    exact ⟨h.eligible.1,h.eligible.2,fun k hk₁ hk₂ hk₃ ↦
      (not_lt_of_ge (h.min_rank k ⟨hk₁,hk₃⟩)) hk₂⟩

theorem shortCycles_card_reconstructed {n : ℕ} (A : Matching n) (d : DiagonalScorePairs n)
    (r : OffDiagonalScoreRows n) (L : ℕ)
    (hs : IsScoreStable ((splitScorePairs A).symm (d,(offDiagonalRowsEquiv n).symm r)) A)
    (ht : ∀ row, Injective (((splitScorePairs A).symm (d,(offDiagonalRowsEquiv n).symm r)) row)) :
    (shortCycles (profileOfScores ((splitScorePairs A).symm (d,(offDiagonalRowsEquiv n).symm r))) A L).card =
      commonForwardCycleCount Finset.univ L (fun i ↦ forwardSuccessorOutcome d i (r i)) := by
  classical
  unfold commonForwardCycleCount realizedForwardCycleCount
  apply congrArg Finset.card
  ext σ
  simp only [shortCycles, Finset.mem_filter, Finset.mem_univ, true_and, mem_commonForwardCycles,
    Finset.subset_univ, Finset.mem_Icc, RealizesDirectedCycle]
  have harc (i) (hi : i ∈ σ.support) :=
    (forwardSuccessorOutcome_eq_some_iff_isSuccessor A d r i
      ⟨σ i, (Equiv.Perm.mem_support.mp hi).symm⟩ hs ht).trans (firstEligible_iff_isSuccessor ..).symm
  constructor
  · rintro ⟨hc, h₁,h₂,h⟩
    exact ⟨⟨hc,h₁,h₂⟩,hc,fun i hi ↦ (harc i hi).mpr (h i hi)⟩
  · rintro ⟨⟨hc,h₁,h₂⟩,-,h⟩
    exact ⟨hc,h₁,h₂,fun i hi ↦ (harc i hi).mp (h i hi)⟩

local instance outcomeSpace (n : ℕ) : MeasurableSpace (Option (Fin n)) := ⊤
local instance outcomeDiscrete (n : ℕ) : DiscreteMeasurableSpace (Option (Fin n)) := ⟨fun _ ↦ trivial⟩

/-- Transfer the per-cell score bound to the normalized finite distribution of row successors. -/
theorem normalized_arc_upper {n : ℕ} (d : DiagonalScorePairs n) (hg : d ∈ goodDiagonalScores n)
    (hx : ∀ i, (diagonalPairAt d i).1 ∈ Ico 0 1)
    (hy : ∀ i, (diagonalPairAt d i).2 ∈ Icc 0 1)
    (hA : 0 < 1 - 192 * (Real.log n)^2/n) (hB : 0 < 1 - 24 * Real.log n/n)
    (hδ : (1 - 192 * (Real.log n)^2/n)⁻¹ * (1 - 24 * Real.log n/n)⁻¹ ≤
      1 + coexposureSuccessorPerturbation n) (hpos : 0 ≤ coexposureSuccessorPerturbation n)
    (i j : Fin n) (hij : i ≠ j) :
    (forwardSuccessorOutcomeLaw d i).real {some j} ≤
      (1+coexposureSuccessorPerturbation n) * (diagonalFemale d j / diagonalFemaleTotal d) := by
  let b := (1+coexposureSuccessorPerturbation n) * (diagonalFemale d j / diagonalFemaleTotal d)
  have hb : 0 ≤ b := mul_nonneg (by linarith) (div_nonneg (hy j).1 (by linarith [hg.1]))
  have h := stableScoreRowLaw_successor_le_of_goodDiagonalScores hg hx hy hA hB hδ i ⟨j,hij⟩
  have hn : stableScoreRowLaw d i univ ≠ 0 := by
    rw [stableScoreRowLaw_eq_smul_normalized d i (hx i) hy, Measure.smul_apply, smul_eq_mul]
    have := normalizedStableScoreRowLaw_isProbabilityMeasure d i (hx i) hy
    simp only [measure_univ, mul_one]
    intro hz
    have he : (normalizedStableScoreRowLaw d i) univ = 1 := measure_univ
    simp [normalizedStableScoreRowLaw, hz] at he
  rw [Measure.real, forwardSuccessorOutcomeLaw_some d i ⟨j,hij⟩, normalizedStableScoreRowLaw,
    Measure.smul_apply, smul_eq_mul]
  apply (ENNReal.toReal_le_of_le_ofReal hb)
  calc
    _ ≤ (stableScoreRowLaw d i univ)⁻¹ * (stableScoreRowLaw d i univ * ENNReal.ofReal b) :=
      mul_le_mul_right h _
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hn (measure_ne_top _ _), one_mul]

theorem tendsto_cutoff_atTop : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem eventually_singleMark_power :
    ∀ᶠ n : ℕ in atTop, (1+coexposureSuccessorPerturbation n)^(cutoff n) ≤ (5/4 : ℝ) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 0
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show 0 < (1/2 : ℝ) by norm_num)).comp_tendsto hnat).bound (Real.log_pos (show (1 : ℝ) < 5/4 by norm_num))
  filter_upwards [hl,hsmall,eventually_coexposureSuccessorPerturbation_bounds] with n hl hn hd
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.1)
  simp only [Real.rpow_one, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg hs.le, Function.comp_apply] at hn
  have hL : (cutoff n : ℝ) ≤ Real.log n := Nat.floor_le hl
  have hb : (cutoff n : ℝ)*coexposureSuccessorPerturbation n ≤ Real.log (5/4) := calc
    _ ≤ (Real.log n) * (1 / Real.sqrt n) := mul_le_mul hL hd.2.2.1 hd.2.1 (by exact hl)
    _ ≤ _ := by rw [← div_eq_mul_one_div]; exact (div_le_iff₀ hs).mpr ((le_abs_self _).trans (by simpa using hn))
  calc
    _ ≤ (Real.exp (coexposureSuccessorPerturbation n))^(cutoff n) :=
      pow_le_pow_left₀ (by linarith [hd.2.1]) (by linarith [Real.add_one_le_exp (coexposureSuccessorPerturbation n)]) _
    _ = Real.exp ((cutoff n : ℝ)*coexposureSuccessorPerturbation n) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := (Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log (by norm_num))

end StableMatchingRefutation
