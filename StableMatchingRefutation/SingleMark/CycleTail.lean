module

public import StableMatchingRefutation.Marking
public import StableMatchingRefutation.SingleMark.Cycles

/-! # The short-cycle upper tail for independent successor rows

Score and cycle arguments adapted from the private LennonPittel development at 74c5030b. -/

@[expose] public section
open Function Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped Topology BigOperators ENNReal
namespace StableMatchingRefutation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]

/-- Independent rows with arc probabilities bounded by a multiple of a common
probability vector have logarithmically many short cycles in expectation. -/
theorem singleMark_cycleMean_le (ν : ι → Measure (Option ι))
    [∀ i, IsProbabilityMeasure (ν i)] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) {a : ℝ} (ha : 1 ≤ a)
    (harc : ∀ i j, i ≠ j → (ν i).real {some j} ≤ a * p j)
    {L : ℕ} (hL : 2 ≤ L) :
    (∫ f, (commonForwardCycleCount Finset.univ L f : ℝ) ∂Measure.pi ν) ≤
      a ^ L * Real.log L := by
  classical
  rw [integral_commonForwardCycleCount_eq_sum_lengths]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 2 L, a^L * (1 / (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk₂, hkL⟩ := Finset.mem_Icc.mp hk
      rw [integral_realizedForwardCycleCount]
      calc
        _ ≤ ∑ σ ∈ commonForwardCycles Finset.univ {k}, a^L * ∏ i ∈ σ.support, p i := by
          apply Finset.sum_le_sum
          intro σ hσ
          obtain ⟨hc, -, hl⟩ := mem_commonForwardCycles.mp hσ
          rw [measureReal_forwardCycleEvent ν hc]
          calc
            _ ≤ ∏ i ∈ σ.support, a * p (σ i) := Finset.prod_le_prod₀
              (fun _ _ ↦ measureReal_nonneg) fun i hi ↦ harc _ _ (Equiv.Perm.mem_support.mp hi).symm
            _ = a^k * ∏ i ∈ σ.support, p i := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.mem_singleton.mp hl,
                σ.prod_comp σ.support p (fun _ hi ↦ Equiv.Perm.mem_support.mpr hi)]
            _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hkL)
              (Finset.prod_nonneg fun i _ ↦ hp i)
        _ = _ := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (cycleReference_upper _ hk₂ p hp hs)
          (pow_nonneg (zero_le_one.trans ha) _)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using shortCycleHarmonic_le_log L L hL)
      (pow_nonneg (zero_le_one.trans ha) _)

/-- One-sided Chebyshev at the paper's cutoff. The absolute constant is uniform in the row laws. -/
theorem singleMark_cycleTail_le (ν : ι → Measure (Option ι))
    [∀ i, IsProbabilityMeasure (ν i)] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) {a : ℝ} (ha : 1 ≤ a)
    (harc : ∀ i j, i ≠ j → (ν i).real {some j} ≤ a * p j)
    {L : ℕ} (hL : 2 ≤ L) (hpow : a^L ≤ 5/4) :
    (Measure.pi ν) {f | 3/2 * Real.log L < (commonForwardCycleCount Finset.univ L f : ℝ)} ≤
      ENNReal.ofReal (20 / Real.log L) := by
  let S : Finset (Equiv.Perm ι) := commonForwardCycles Finset.univ (Finset.Icc 2 L)
  let X (f : ι → Option ι) := (realizedForwardCycleCount S f : ℝ)
  let m := ∫ f, X f ∂Measure.pi ν
  have hl : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hm : m ≤ 5/4 * Real.log L := (singleMark_cycleMean_le ν p hp hs ha harc hL).trans
    (mul_le_mul_of_nonneg_right hpow hl.le)
  have sub : {f | 3/2 * Real.log L < X f} ⊆ {f | Real.log L/4 ≤ |X f - m|} := by
    intro f hf
    change Real.log L/4 ≤ |X f - m|
    refine le_trans ?_ (le_abs_self _)
    change 3/2 * Real.log L < X f at hf
    linarith
  have hv := variance_realizedForwardCycleCount_le ν S
    (fun σ hσ ↦ (mem_commonForwardCycles.mp hσ).1)
  refine (measure_mono sub).trans ((meas_ge_le_variance_div_sq
    (realizedForwardCycleCount_memLp (Measure.pi ν) S) (show 0 < Real.log L/4 by positivity)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  calc
    _ ≤ (5/4 * Real.log L) / (Real.log L/4)^2 :=
      div_le_div_of_nonneg_right (hv.trans hm) (sq_nonneg _)
    _ = _ := by field_simp; ring

end StableMatchingRefutation
