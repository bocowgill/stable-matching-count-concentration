module

public import StableMatchingRefutation.ComparableLabels
public import StableMatchingRefutation.PairComparableSum
public import StableMatchingRefutation.TwoMark.PaperUpper

/-! # From the sharp common-size envelope to the actual comparable count -/

@[expose] public section
open StableMarriage Finset Filter
open scoped Topology

namespace StableMatchingRefutation

/-- The mass of one direction of distinct comparable labels with exactly `m` moved men.
The factor counting base matchings is already included. -/
noncomputable def comparableMovedMass (n m : ℕ) : ℝ :=
  (n.factorial : ℝ) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
    ∑ d : derangements S, betterBaseProb 1 d.val.ofSubtype

theorem comparableMovedMass_nonneg (n m : ℕ) : 0 ≤ comparableMovedMass n m := by
  unfold comparableMovedMass betterBaseProb
  positivity

theorem expectedComparablePairs_eq_twice_sum_movedMass (n : ℕ) :
    expectedComparablePairs n = 2 * ∑ m ∈ Icc 2 n, comparableMovedMass n m := by
  rw [expectedComparablePairs_eq_moved_derangement_sum, mul_assoc, Finset.mul_sum]
  rfl

/-- Summing an arbitrary uniform fixed-label envelope over one moved-size sector gives
the exact derangement fraction, not just a bound by one. -/
theorem comparableMovedMass_le_of_fixedLabel {n m : ℕ} (hm : m ≤ n) {B : ℝ}
    (h : ∀ S ∈ (univ : Finset (Fin n)).powersetCard m, ∀ d : derangements S,
      ((n.factorial : ℝ)^2 / (n-m).factorial) * betterBaseProb 1 d.val.ofSubtype ≤ B) :
    comparableMovedMass n m ≤ ((numDerangements m : ℝ)/m.factorial) * B := by
  classical
  let K := (n.factorial : ℝ)^2 / (n-m).factorial
  have hK : 0 < K := by dsimp [K]; positivity
  have hh (S) (hS : S ∈ (univ : Finset (Fin n)).powersetCard m) :
      ∑ d : derangements S, betterBaseProb 1 d.val.ofSubtype ≤ (numDerangements m : ℝ) * (B/K) := by
    refine (sum_le_sum (fun (d : derangements S) _ ↦
      (le_div_iff₀ hK).mpr ((mul_comm ..).trans_le (h S hS d)))).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_univ, card_derangements_eq_numDerangements,
      Fintype.card_coe, (mem_powersetCard.mp hS).2]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hh) (Nat.cast_nonneg n.factorial)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  have hfac : (n.choose m : ℝ)*m.factorial*(n-m).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  dsimp only [K]
  field_simp
  linear_combination (numDerangements m : ℝ) * B * hfac

private theorem comparableBulkWeight_le {n : ℕ} (S : Finset ℕ)
    (hs : ∀ m ∈ S, m < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ m ∈ S, (a * Real.log (n-m : ℕ) + b) / (n-m : ℕ) ≤
      a * comparableLogSizeSum n + b * (1 + Real.log n) := by
  let K := S.image (n - ·)
  have hK : K ⊆ Icc 1 n := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨by have := hs m hm; omega, Nat.sub_le _ _⟩
  have hrec : ∑ k ∈ K, (k : ℝ)⁻¹ ≤ 1 + Real.log n := by
    refine (sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ ↦ by positivity)).trans ?_
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log n
  have he : ∑ k ∈ K, (a * Real.log k + b) / k =
      ∑ m ∈ S, (a * Real.log (n-m : ℕ) + b) / (n-m : ℕ) :=
    sum_image (fun m hm j hj he ↦ by have := hs m hm; have := hs j hj; omega)
  rw [← he]
  simp only [add_div, mul_div_assoc, div_eq_mul_inv b, sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (comparableLogSizeSum_subset hK) ha)
    (mul_le_mul_of_nonneg_left hrec hb)

/-- Size assembly for any central window with a vanishing normalized exterior.
There is no independence or uniformity assumption about individual relative permutations.
The second factor `exp(-1)` comes from the actual derangement proportion uniformly on
the central moved sizes; the full logarithmic size sum contributes the compensating half. -/
theorem comparableUpper_of_movedMass_radial_envelope {S : ℕ → Finset ℕ} {c q : ℕ → ℝ}
    (hS : ∀ᶠ n in atTop, S n ⊆ Icc 2 n ∧ ∀ m ∈ S n, m < n ∧ n ≤ 2*m)
    (hpos : ∀ᶠ n in atTop, 0 ≤ c n ∧ 0 ≤ q n)
    (hc : Tendsto c atTop (𝓝 (Real.exp (-1))))
    (hq : Tendsto (fun n : ℕ ↦ q n / Real.log n) atTop (𝓝 0))
    (hex : Tendsto (fun n : ℕ ↦ (∑ m ∈ (Icc 2 n \ S n), comparableMovedMass n m) /
      ((n : ℝ)*Real.log n)^2) atTop (𝓝 0))
    (hsharp : ∀ᶠ n in atTop, ∀ m ∈ S n, comparableMovedMass n m ≤
      (n : ℝ)^2 * ((numDerangements m : ℝ) / m.factorial) *
        ((c n * Real.log (n-m : ℕ) + q n) / (n-m : ℕ))) :
    ComparableUpper := by
  intro ε hε
  let z := Real.exp (-1)
  let D := z + ε / (2*(1+z))
  have hz : 0 < z := Real.exp_pos _
  have hD : z < D := lt_add_of_pos_right _ (by positivity)
  have hDe : D*z < z^2 + ε := by
    dsimp [D]
    field_simp
    nlinarith [mul_pos hε hz]
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq' := hq.mul ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hlog))
  have hlim := (hex.add (((hc.mul tendsto_comparableLogSizeSum_div_log_sq).add hq').const_mul D)).const_mul 2
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp numDerangements_tendsto_inv_e).2 D hD)
  have hε' := (tendsto_order.mp hlim).2 (z^2+ε) (by change 2*(0+D*(_*(1/2)+0*(1+0))) < _; linarith)
  filter_upwards [hS,hpos,hsharp,hε', eventually_ge_atTop (2*N),
    hlog.eventually_gt_atTop 0, eventually_gt_atTop (0:ℕ)] with n hs hpos he hε' hn hln hn'
  have hb : ∑ m ∈ S n, comparableMovedMass n m ≤ (n : ℝ)^2 * D *
      (c n * comparableLogSizeSum n + q n * (1+Real.log n)) := calc
    _ ≤ ∑ m ∈ S n, (n:ℝ)^2 * D * ((c n * Real.log (n-m : ℕ) + q n) / (n-m : ℕ)) := by
      apply sum_le_sum
      intro m hm
      have hdm := (hN m (by have := (hs.2 m hm).2; omega)).le
      refine (he m hm).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdm (sq_nonneg _)) ?_)
      exact div_nonneg (add_nonneg (mul_nonneg hpos.1 (Real.log_natCast_nonneg _)) hpos.2) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (comparableBulkWeight_le _ (fun m hm ↦ (hs.2 m hm).1) hpos.1 hpos.2)
        (mul_nonneg (sq_nonneg _) (hz.le.trans hD.le))
  have heq : ∑ m ∈ Icc 2 n, comparableMovedMass n m =
      (∑ m ∈ (Icc 2 n \ S n), comparableMovedMass n m) + ∑ m ∈ S n, comparableMovedMass n m :=
    (sum_sdiff hs.1).symm
  rw [expectedComparablePairs_eq_twice_sum_movedMass, heq]
  have hzn : z = (Real.exp 1)⁻¹ := Real.exp_neg _
  rw [← hzn]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hb _) (by norm_num)) (sq_nonneg _)) ?_
  convert hε'.le using 1
  field_simp
  ring

end StableMatchingRefutation
