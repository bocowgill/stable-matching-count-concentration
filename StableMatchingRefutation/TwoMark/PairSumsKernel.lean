module

public import StableMatchingRefutation.TwoMark.PairEnvelopeSizes
public import StableMatchingRefutation.SingleMark.PittelFirstMoment

/-! # Summing the two-mark size envelope

The regular range in the concentration manuscript is
`floor (log n) ≤ u,v ≤ n / (log n)^6`. A row or column outside it is charged to
one of the two exceptional blocks in the exact row sum.
-/

@[expose] public section
open Filter Finset StableMarriage
open scoped Topology
namespace StableMatchingRefutation

/-- The two-sided size cutoff of the concentration manuscript. -/
def RegularIncSizes (n : ℕ) (p : ℕ × ℕ) : Prop :=
  cutoff n ≤ p.1 ∧ cutoff n ≤ p.2 ∧
    (p.1 : ℝ) ≤ (n : ℝ) / (Real.log n)^6 ∧ (p.2 : ℝ) ≤ (n : ℝ) / (Real.log n)^6

private theorem kernel_nn (n : ℕ) (p : ℕ × ℕ) : 0 ≤ sizeKernel n p.1 p.2 := by
  unfold sizeKernel
  positivity

private def sizeRow (n i : ℕ) : Finset (ℕ × ℕ) :=
  (range (n - (i + 1))).image fun j ↦ (i + 1, j + 1)

private theorem sizeRow_subset_sum {n : ℕ} (s : Finset (ℕ × ℕ)) (rows : Finset ℕ)
    (hs : ∀ p ∈ s, ValidPairSizes n p) (hr : ∀ p ∈ s, p.1 - 1 ∈ rows) :
    ∑ p ∈ s, sizeKernel n p.1 p.2 ≤
      ∑ i ∈ rows, ∑ j ∈ range (n-(i+1)), sizeKernel n (i+1) (j+1) := by
  have hsub : s ⊆ rows.biUnion (sizeRow n) := by
    rintro ⟨u,v⟩ hp
    have ⟨hu,hv,hsum⟩ := hs _ hp
    change 2 ≤ u at hu
    change 2 ≤ v at hv
    change u + v ≤ n at hsum
    exact mem_biUnion.mpr ⟨u-1, hr _ hp, mem_image.mpr ⟨v-1, mem_range.mpr (by omega),
      Prod.ext (by dsimp; omega) (by dsimp; omega)⟩⟩
  have hd : Set.PairwiseDisjoint (↑rows) (sizeRow n) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    obtain ⟨a, _, rfl⟩ := mem_image.mp hpi
    obtain ⟨b, _, h⟩ := mem_image.mp hpj
    exact hne (Nat.add_right_cancel (congrArg Prod.fst h).symm)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ kernel_nn n p)).trans_eq ?_
  rw [sum_biUnion hd]
  refine sum_congr rfl fun i _ ↦ ?_
  exact sum_image (fun a _ b _ hab ↦ Nat.add_right_cancel (congrArg Prod.snd hab))

/-- The mass of any collection of feasible bins is at most one harmonic factor. -/
theorem sum_sizeKernel_le_log {n : ℕ} (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, ValidPairSizes n p) :
    ∑ p ∈ s, sizeKernel n p.1 p.2 ≤ (n : ℝ)^2 * (1 + Real.log n) := by
  have h := sizeRow_subset_sum s (range n) hs fun p hp ↦ mem_range.mpr (by
    have ⟨hu,hv,hsum⟩ := hs p hp
    omega)
  have hb := kernel_block_le n 0 n (Nat.zero_le _)
  rw [Nat.Ico_zero_eq_range, harmonic_zero, Rat.cast_zero, sub_zero] at hb
  exact (h.trans hb).trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (sq_nonneg _))

private theorem exceptional_row_sum {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 1 ≤ t)
    (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, ValidPairSizes n p)
    (he : ∀ p ∈ s, p.1 ≤ ⌊t⌋₊ ∨ ⌊(n : ℝ) / t^6⌋₊ < p.1) :
    ∑ p ∈ s, sizeKernel n p.1 p.2 ≤ (n : ℝ)^2 * (2 + 7*Real.log t) := by
  let lo (p : ℕ × ℕ) := p.1 ≤ ⌊t⌋₊
  classical
  rw [← sum_filter_add_sum_filter_not s lo]
  apply (add_le_add (sizeRow_subset_sum _ (range ⌊t⌋₊) _ _) (sizeRow_subset_sum _
    (Ico ⌊(n : ℝ)/t^6⌋₊ n) _ _)).trans (kernel_exceptional_blocks_le n hn ht)
  · exact fun p hp ↦ hs p (mem_filter.mp hp).1
  · intro p hp
    obtain ⟨hps, hl⟩ := mem_filter.mp hp
    change p.1 ≤ ⌊t⌋₊ at hl
    have ⟨hu,hv,hsum⟩ := hs p hps
    exact mem_range.mpr (by omega)
  · exact fun p hp ↦ hs p (mem_filter.mp hp).1
  · intro p hp
    obtain ⟨hps, hl⟩ := mem_filter.mp hp
    have hh := (he p hps).resolve_left hl
    have ⟨hu,hv,hsum⟩ := hs p hps
    exact mem_Ico.mpr ⟨by omega, by omega⟩

/-- The two-coordinate exceptional sector costs at most twice one exceptional row block. -/
theorem sum_sizeKernel_exceptional_le {n : ℕ} (hn : 0 < n) (ht : 1 ≤ Real.log n)
    (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, ValidPairSizes n p)
    (he : ∀ p ∈ s, ¬ RegularIncSizes n p) :
    ∑ p ∈ s, sizeKernel n p.1 p.2 ≤ 2 * ((n : ℝ)^2 * (2 + 7*Real.log (Real.log n))) := by
  classical
  let t := Real.log n
  let bad (u : ℕ) := u ≤ ⌊t⌋₊ ∨ ⌊(n : ℝ)/t^6⌋₊ < u
  have good {u : ℕ} (h : ¬ bad u) : cutoff n ≤ u ∧ (u : ℝ) ≤ (n : ℝ)/t^6 := by
    change ¬ (_ ∨ _) at h
    obtain ⟨hl,hh⟩ := not_or.mp h
    exact ⟨(lt_of_not_ge hl).le, (Nat.le_floor_iff (by positivity)).mp (le_of_not_gt hh)⟩
  let L := s.filter fun p ↦ bad p.1
  let R := s.filter fun p ↦ ¬ bad p.1
  have hr (p) (hp : p ∈ R) : bad p.2 := by
    obtain ⟨hps,hnl⟩ := mem_filter.mp hp
    by_contra hnR
    exact he p hps ⟨(good hnl).1,(good hnR).1,(good hnl).2,(good hnR).2⟩
  have hL := exceptional_row_sum hn ht L (fun p hp ↦ hs p (mem_filter.mp hp).1)
    (fun p hp ↦ (mem_filter.mp hp).2)
  let T := R.map (Equiv.prodComm ℕ ℕ).toEmbedding
  have hT : ∀ p ∈ T, ValidPairSizes n p ∧ bad p.1 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    have ⟨hu,hv,hh⟩ := hs q (mem_filter.mp hq).1
    exact ⟨⟨hv,hu,by simpa [add_comm] using hh⟩, hr _ hq⟩
  have hR := exceptional_row_sum hn ht T (fun p hp ↦ (hT p hp).1) (fun p hp ↦ (hT p hp).2)
  have hswap : ∑ p ∈ T, sizeKernel n p.1 p.2 = ∑ p ∈ R, sizeKernel n p.1 p.2 := by
    dsimp only [T]
    rw [sum_map]
    exact sum_congr rfl fun p hp ↦ (sizeKernel_symmetric (hs p (mem_filter.mp hp).1).2.2).symm
  rw [hswap] at hR
  rw [← sum_filter_add_sum_filter_not s (fun p ↦ bad p.1), two_mul]
  exact add_le_add hL hR

/-- Finite bound on the sum of bin weights. Only the regular bins pay the saving. -/
theorem sum_inc_weights_le {n : ℕ} (hn : 0 < n) (ht : 1 ≤ Real.log n) {C e : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ e) (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, ValidPairSizes n p)
    (w : ℕ × ℕ → ℝ)
    (hg : ∀ p ∈ s, RegularIncSizes n p →
      w p ≤ e * (C * (1 + Real.log n) * sizeKernel n p.1 p.2))
    (hb : ∀ p ∈ s, ¬ RegularIncSizes n p →
      w p ≤ C * (1 + Real.log n) * sizeKernel n p.1 p.2) :
    ∑ p ∈ s, w p ≤ C * (1 + Real.log n) * (n : ℝ)^2 *
      (e * (1 + Real.log n) + 2 * (2 + 7 * Real.log (Real.log n))) := by
  classical
  let G := s.filter (RegularIncSizes n)
  let J := s.filter fun p ↦ ¬ RegularIncSizes n p
  have hlog := Real.log_natCast_nonneg n
  have h₁ : ∑ p ∈ G, w p ≤ (e * (C * (1 + Real.log n))) *
      ((n : ℝ)^2 * (1 + Real.log n)) := calc
    _ ≤ ∑ p ∈ G, e * (C * (1 + Real.log n)) * sizeKernel n p.1 p.2 :=
      sum_le_sum fun p hp ↦ by simpa [mul_assoc] using hg p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_sizeKernel_le_log G (fun p hp ↦ hs p
        (mem_filter.mp hp).1)) (by positivity)
  have h₂ : ∑ p ∈ J, w p ≤ C * (1 + Real.log n) *
      (2 * ((n : ℝ)^2 * (2 + 7*Real.log (Real.log n)))) := calc
    _ ≤ ∑ p ∈ J, C * (1 + Real.log n) * sizeKernel n p.1 p.2 :=
      sum_le_sum fun p hp ↦ hb p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_sizeKernel_exceptional_le hn ht J
        (fun p hp ↦ hs p (mem_filter.mp hp).1) (fun p hp ↦ (mem_filter.mp hp).2)) (by positivity)
  rw [← sum_filter_add_sum_filter_not s (RegularIncSizes n)]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Any vanishing regular-bin saving, together with the unrestricted exceptional
envelope, makes the total negligible compared with the squared first moment. -/
theorem tendsto_sizeMassSum_div_mean_sq
    (s : ℕ → Finset (ℕ × ℕ)) (hs : ∀ n p, p ∈ s n → ValidPairSizes n p)
    (w : ℕ → ℕ × ℕ → ℝ) (hw : ∀ n p, 0 ≤ w n p)
    {C : ℝ} (hC : 0 ≤ C) {e : ℕ → ℝ} (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (he0 : Tendsto e atTop (𝓝 0))
    (hbins : ∀ᶠ n in atTop, ∀ p ∈ s n,
      (RegularIncSizes n p →
        w n p ≤ e n * (C * (1 + Real.log n) * sizeKernel n p.1 p.2)) ∧
      (¬ RegularIncSizes n p → w n p ≤ C * (1 + Real.log n) * sizeKernel n p.1 p.2)) :
    Tendsto (fun n ↦ (∑ p ∈ s n, w n p) / expectedNumStableMatchings n ^ 2) atTop (𝓝 0) := by
  let t (n : ℕ) := Real.log n
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n ↦ (1 : ℝ) / t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hl : Tendsto (fun n ↦ Real.log (t n) / t n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht
  have hA : Tendsto (fun n ↦ 1 + 1 / t n) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hi
  have hB : Tendsto (fun n ↦ 2 * (1 / t n) + 7 * (Real.log (t n) / t n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hi.const_mul 2).add (hl.const_mul 7)
  have hup : Tendsto (fun n ↦ (C * (1 + 1/t n)) *
      (e n * (1 + 1/t n) + 2 * (2 * (1/t n) + 7 * (Real.log (t n) / t n))) /
      (expectedNumStableMatchings n / ((n : ℝ) * t n))^2) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero, zero_div] using!
      (((hA.const_mul C).mul ((he0.mul hA).add (hB.const_mul 2))).div
        (tendsto_expectedNumStableMatchings_div_size_log.pow 2) (by positivity))
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    div_nonneg (sum_nonneg (fun p _ ↦ hw n p)) (sq_nonneg _)) ?_ hup
  filter_upwards [he, hbins, ht.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ)]
    with n hen hbin ht1 hn
  have htn : t n ≠ 0 := by linarith
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := sum_inc_weights_le hn ht1 hC hen (s n) (hs n) (w n)
    (fun p hp ↦ (hbin p hp).1) (fun p hp ↦ (hbin p hp).2)
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  change C * (1 + t n) * (n : ℝ)^2 * (e n * (1 + t n) + 2 * (2 + 7 * Real.log (t n))) /
    expectedNumStableMatchings n ^ 2 = _
  field_simp [htn, hn', (mean_pos n).ne']
  ring

end StableMatchingRefutation
