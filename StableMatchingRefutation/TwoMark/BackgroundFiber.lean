module

public import StableMatchingRefutation.PairBackground
public import StableMatchingRefutation.TwoMark.CommonRows

/-! # The lower tail of actual common short cycles on a joint-stability fiber -/

@[expose] public section

open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal Topology

namespace StableMatchingRefutation

local instance (n : ℕ) : MeasurableSpace (Option (Fin n)) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (Option (Fin n)) := ⟨fun _ ↦ trivial⟩

/-- A lower-tail estimate for the paper's actual common short-cycle count, conditional only
on the two marked arrays and joint stability. It is uniform over all regular right marks
and over all label pairs with sufficiently few noncommon workers. -/
theorem eventually_jointSpouse_commonCycleCount_tail :
    ∀ᶠ n : ℕ in atTop, ∀ (A B : Matching n),
      ((commonMatchingLabels A B)ᶜ.card : ℝ) ≤ 2 * n / logSize n ^ 6 →
      ∀ᵐ d ∂jointSpouseScoreLaw A B,
        d ∈ jointMarkedNonblocking A B → JointRightRegular d →
        jointOffSpouseProbabilityLaw d {v |
          let x := (splitTwoMatchingScores A B).symm (d, v)
          (((shortCycles (profileOfScores x) B (cutoff n)).filter
            (fun σ ↦ σ.support ⊆ commonMatchingLabels A B)).card : ℝ) <
              9/10 * Real.log (cutoff n)} ≤ ENNReal.ofReal (380 / Real.log (cutoff n)) := by
  classical
  filter_upwards [eventually_pairBackground_cycleTail, eventually_gt_atTop (1 : ℕ)] with n hn h₁
  intro A B hsize
  filter_upwards [ae_jointSpouse_thresholds A B, ae_jointSpouse_ae_commonCycleCount_eq A B]
    with d hd hcount
  intro hm hg
  let C := commonMatchingLabels A B
  let y := fun j : Fin n ↦ jointWomanSpouseScoreRight d (B j)
  let p := fun j ↦ y j / jointRightTotal d
  have ht : 0 < logSize n := Real.log_pos (by exact_mod_cast h₁)
  have hY : 0 < jointRightTotal d := (pow_pos ht 4).trans_le hg.1
  have hp (j) : 0 ≤ p j := div_nonneg (hd.2.2.2 _).1 hY.le
  have hs : ∑ j, p j = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div]
    exact div_self hY.ne'
  have hpos := (jointOffSpouseScoreLaw_nonblocking_pos d hd.1 hd.2.1).ne'
  let (i : Fin n) := jointCommonSuccessorLaw_isProbabilityMeasure d hpos i
  have harc (i : Fin n) (hi : i ∈ C) (j : Fin n) (_ : j ∈ C) (hij : i ≠ j) :=
    jointCommonSuccessorLaw_some_lower_of_regular d
      (⟨i, mem_commonMatchingLabels.mp hi⟩ : CommonMan A B) ⟨j, hij⟩ ht hg
      (hd.2.1 i) hd.2.2.1 hd.2.2.2
  have htail := hn (jointCommonSuccessorLaw d) C p hp hs (fun j ↦ hg.2.2 (B j)) hsize harc
  let E := {f : Fin n → Option (Fin n) |
    (commonForwardCycleCount C (cutoff n) f : ℝ) < 9/10 * Real.log (cutoff n)}
  have hE : MeasurableSet E := Set.Finite.measurableSet (Set.toFinite E)
  refine le_trans (le_of_eq ?_) htail
  rw [← (measurePreserving_jointCommonSuccessors d hpos).measure_preimage hE.nullMeasurableSet]
  apply measure_congr
  filter_upwards [hcount] with v hv
  exact congrArg (fun k : ℕ ↦ (k : ℝ) < 9/10 * Real.log (cutoff n)) (hv hm (cutoff n)).symm

end StableMatchingRefutation
