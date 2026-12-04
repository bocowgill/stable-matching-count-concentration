module

public import StableMatchingRefutation.PairComparableSum

/-! # Coarse exceptional-size bound in the original moved-size index -/

@[expose] public section

open Finset Filter
open scoped Topology

namespace StableMatchingRefutation

/-- In this predicate `m` is the moved size. The positive complementary size
`n-m` in the coarse bound is counted inclusively at both cutoff boundaries. -/
def comparableExceptionalMoved (n m : ℕ) (t : ℝ) : Prop :=
  m < n ∧ ((n-m-1) < ⌊t⌋₊ ∨ ⌊(n : ℝ)/t⌋₊-1 ≤ n-m-1)

/-- Sum any coarse estimate `W(m) ≤ C/(n-m)` on exceptional positive deficits.
The arbitrary finite set can omit moved sizes which label counts forbid. -/
theorem comparableExceptionalMovedRows_le {n : ℕ} (hn : 0 < n) {t C : ℝ}
    (ht : 1 ≤ t) (hC : 0 ≤ C) {s : Finset ℕ} {W : ℕ → ℝ}
    (hs : ∀ m ∈ s, comparableExceptionalMoved n m t)
    (hW : ∀ m ∈ s, W m ≤ C / ((n-m : ℕ) : ℝ)) :
    ∑ m ∈ s, W m ≤ C * (3+2*Real.log t) := by
  let f (m : ℕ) := n-m-1
  let r (i : ℕ) : ℝ := ((i : ℝ)+1)⁻¹
  let L := range ⌊t⌋₊
  let H := Ico (⌊(n : ℝ)/t⌋₊-1) n
  have hinj : Set.InjOn f s := by
    intro m hm l hl h
    have := (hs m hm).1
    have := (hs l hl).1
    dsimp [f] at h; omega
  have hsub : s.image f ⊆ L ∪ H := by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨hnm,hl|hh⟩ := hs m hm
    · exact mem_union_left _ (mem_range.mpr hl)
    · exact mem_union_right _ (mem_Ico.mpr ⟨hh, by dsimp [f]; omega⟩)
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by dsimp [r]; positivity
  have hu : ∑ i ∈ L ∪ H, r i ≤ (∑ i ∈ L, r i) + ∑ i ∈ H, r i := by
    rw [← sum_union_inter]
    linarith [sum_nonneg (s := L ∩ H) (fun i _ ↦ hr i)]
  calc
    _ ≤ ∑ m ∈ s, C * r (f m) := by
      apply sum_le_sum
      intro m hm
      have hp := (hs m hm).1
      have hf : ((n-m : ℕ) : ℝ) = (f m : ℝ) + 1 := by
        exact_mod_cast (show n-m = f m+1 by dsimp [f]; omega)
      simpa [r, ← hf, div_eq_mul_inv] using hW m hm
    _ = C * ∑ i ∈ s.image f, r i := by rw [← mul_sum, sum_image hinj]
    _ ≤ C * (3+2*Real.log t) := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hr i).trans
        (hu.trans (comparableExceptionalReciprocal_le n hn ht))) hC

/-- Once the true positive-deficit rows and the all-moved row obey their coarse
bounds, their total exceptional normalized contribution tends to zero.
The endpoint may have a different constant from the ordinary coarse rows. -/
theorem tendsto_comparableExceptionalMovedRows {s : ℕ → Finset ℕ} {W : ℕ → ℕ → ℝ}
    {e δ : ℕ → ℝ} {C D : ℝ} (hC : 0 ≤ C)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hgood : ∀ᶠ n in atTop, 0 ≤ δ n ∧ 0 ≤ e n ∧ e n ≤ D*(n : ℝ)^2 ∧
      ∀ m ∈ s n, comparableExceptionalMoved n m ((n : ℝ)^(δ n)) ∧
        0 ≤ W n m ∧ W n m ≤ (C*(n : ℝ)^2*(1+Real.log n)) / ((n-m : ℕ) : ℝ)) :
    Tendsto (fun n : ℕ ↦ (e n + ∑ m ∈ s n, W n m) / ((n : ℝ)*Real.log n)^2)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ ↦ 1 / Real.log n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
  have hlim := ((hi.pow 2).const_mul D).add
    ((((tendsto_const_nhds (x := (1 : ℝ))).add hi).const_mul C).mul
      ((hi.const_mul 3).add (hδ.const_mul 2)))
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [hgood] with n h
    exact div_nonneg (add_nonneg h.2.1 (sum_nonneg fun m hm ↦ (h.2.2.2 m hm).2.1))
      (sq_nonneg _)
  · filter_upwards [hgood, hl.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℕ)]
      with n h hlog hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsum := comparableExceptionalMovedRows_le (n := n) (by omega)
      (Real.one_le_rpow (by exact_mod_cast hn.le) h.1) (by positivity)
      (fun m hm ↦ (h.2.2.2 m hm).1) (fun m hm ↦ (h.2.2.2 m hm).2.2)
    rw [Real.log_rpow hn'] at hsum
    refine (div_le_div_of_nonneg_right (add_le_add h.2.2.1 hsum) (sq_nonneg _)).trans_eq ?_
    field_simp
    ring

end StableMatchingRefutation
