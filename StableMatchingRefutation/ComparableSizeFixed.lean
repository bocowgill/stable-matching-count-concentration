module

public import StableMatchingRefutation.ComparableSizeAssembly
public import StableMatchingRefutation.ComparableCoarse
public import StableMatchingRefutation.ComparableLabelsIntegral
public import StableMatchingRefutation.PairComparableSumExceptional

/-! # The actual comparable-count exterior and sharp-central fixed-label reduction -/

@[expose] public section
open StableMarriage Finset Filter
open scoped Topology
namespace StableMatchingRefutation

private theorem derangementFraction_le_one (m : ℕ) :
    (numDerangements m : ℝ)/m.factorial ≤ 1 := by
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (calc
    numDerangements m = Fintype.card (derangements (Fin m)) := card_derangements_fin_eq_numDerangements.symm
    _ ≤ Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_subtype_le _
    _ = m.factorial := by simp [Fintype.card_perm])

private theorem extSetup {n m : ℕ} (hm : 0 < m) {S : Finset (Fin n)}
    (hS : S ∈ (univ : Finset (Fin n)).powersetCard m) (d : derangements S) :
    (1 : Matching n) ≠ d.val.ofSubtype ∧
      (pairOrientedMovedMen (1 : Matching n) d.val.ofSubtype univ).card = m := by
  have hu := (mem_powersetCard.mp hS).2
  refine ⟨?_,?_⟩
  · intro he
    have hs := support_extend_derangement S d
    rw [← he] at hs
    have := congrArg Finset.card hs
    simp [hu] at this
    omega
  · simpa only [one_mul, hu] using congrArg Finset.card (pairOrientedMovedMen_extend
      (1 : Matching n) S d)

theorem comparableMovedMass_coarse {n m : ℕ} (hm : 0 < m) (hmt : m < n) :
    comparableMovedMass n m ≤ (Real.exp 72 * (n:ℝ)^2 * (1+Real.log n)) / ((n-m : ℕ):ℝ) := by
  refine (comparableMovedMass_le_of_fixedLabel hmt.le (B :=
    Real.exp 72 * (1+Real.log n) * (n:ℝ)^2 / (n-m : ℕ)) ?_).trans ?_
  · intro S hS d
    obtain ⟨hne,hu⟩ := extSetup hm hS d
    rw [betterBaseProb_eq_full_orientation hne]
    simpa using comparable_labeled_coarse (1 : Matching n) d.val.ofSubtype univ hu
      (by simp [pairOrientedMovedMen]) hm hmt
  · have hlog := Real.log_natCast_nonneg n
    calc
      _ ≤ 1 * (Real.exp 72 * (1+Real.log n) * (n:ℝ)^2 / (n-m : ℕ)) :=
        mul_le_mul_of_nonneg_right (derangementFraction_le_one m) (by positivity)
      _ = _ := by ring

theorem comparableMovedMass_endpoint {n : ℕ} (hn : 0 < n) :
    comparableMovedMass n n ≤ Real.exp 72 * (n:ℝ)^2 := by
  refine (comparableMovedMass_le_of_fixedLabel (n := n) (m := n) le_rfl (B := Real.exp 72*(n:ℝ)^2) ?_).trans ?_
  · intro S hS d
    obtain ⟨hne,hu⟩ := extSetup hn hS d
    rw [betterBaseProb_eq_full_orientation hne]
    simpa using comparable_labeled_coarse_endpoint (1 : Matching n) d.val.ofSubtype univ hu
      (by simp [pairOrientedMovedMen]) hn
  · exact (mul_le_mul_of_nonneg_right (derangementFraction_le_one n) (by positivity)).trans_eq (one_mul _)

/-- Central moved sizes: the common size is positive and avoids both exceptional
harmonic tails. The floor shifts exclude both borderline sizes from the central index. -/
noncomputable def comparableCentralMovedSet (n : ℕ) (t : ℝ) : Finset ℕ := by
  classical
  exact (Icc 2 n).filter fun m ↦ m < n ∧ ¬ comparableExceptionalMoved n m t

theorem comparableMovedExterior_vanishes {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 ≤ δ n) :
    Tendsto (fun n : ℕ ↦ (∑ m ∈ (Icc 2 n \ comparableCentralMovedSet n ((n:ℝ)^(δ n))),
      comparableMovedMass n m) / ((n:ℝ)*Real.log n)^2) atTop (𝓝 0) := by
  classical
  let T n := Icc 2 n \ comparableCentralMovedSet n ((n:ℝ)^(δ n))
  let S (n : ℕ) := (T n).erase n
  have h := tendsto_comparableExceptionalMovedRows (s := S) (W := comparableMovedMass)
    (e := fun n ↦ comparableMovedMass n n) (C := Real.exp 72) (D := Real.exp 72)
    (Real.exp_pos _).le hδ (by
      filter_upwards [hpos, eventually_ge_atTop 2] with n hn h2
      refine ⟨hn,comparableMovedMass_nonneg _ _,comparableMovedMass_endpoint (by omega),?_⟩
      intro m hm
      obtain ⟨hmn,hT⟩ := mem_erase.mp hm
      obtain ⟨hi,hnc⟩ := mem_sdiff.mp hT
      have hmt : m < n := lt_of_le_of_ne (mem_Icc.mp hi).2 hmn
      have hex : comparableExceptionalMoved n m ((n:ℝ)^(δ n)) := by
        by_contra hh
        exact hnc (mem_filter.mpr ⟨hi,hmt,hh⟩)
      exact ⟨hex,comparableMovedMass_nonneg _ _,comparableMovedMass_coarse (by have := (mem_Icc.mp hi).1; omega) hmt⟩)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnT : n ∈ T n := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hn,le_rfl⟩,fun h ↦
    (lt_irrefl n) (mem_filter.mp h).2.1⟩
  rw [add_comm, Finset.sum_erase_add _ _ hnT]

private theorem centralMoved_mem_bounds {n m : ℕ} {t : ℝ} (ht : 2 ≤ t)
    (hm : m ∈ comparableCentralMovedSet n t) :
    m ∈ Icc 2 n ∧ m < n ∧ t ≤ (n-m : ℕ) ∧ ((n-m : ℕ):ℝ) ≤ n/t ∧ n ≤ 2*m := by
  classical
  obtain ⟨hi,hlt,hnot⟩ := mem_filter.mp hm
  have hlo : ⌊t⌋₊ ≤ n-m-1 := le_of_not_gt fun h ↦ hnot ⟨hlt,Or.inl h⟩
  have hhi : n-m-1 < ⌊(n:ℝ)/t⌋₊-1 := lt_of_not_ge fun h ↦ hnot ⟨hlt,Or.inr h⟩
  have hltfloor : ⌊t⌋₊+1 ≤ n-m := by omega
  have hlo' := (Nat.lt_floor_add_one t).le
  have hnat : (n-m : ℕ) < ⌊(n:ℝ)/t⌋₊ := by omega
  have hreal := (Nat.lt_of_lt_floor hnat).le
  refine ⟨hi,hlt,hlo'.trans (by exact_mod_cast hltfloor),hreal,?_⟩
  have hhalf := hreal.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num : (0:ℝ)<2) ht)
  rw [Nat.cast_sub hlt.le] at hhalf
  exact_mod_cast (show (n:ℝ) ≤ 2*m by linarith)

/-- Final size-sum reduction. Only the fixed-label analytic estimate remains; all
exterior sizes, including the derangements with no common workers, are accounted for.
Here the common size ranges from `(log n)^4` to `n/(log n)^4`. -/
theorem comparableUpper_of_polylog_fixedLabel {c q : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (Real.exp (-1))))
    (hq : Tendsto (fun n : ℕ ↦ q n / Real.log n) atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 ≤ c n ∧ 0 ≤ q n)
    (hsharp : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Icc 2 n, m < n →
      (Real.log n)^4 ≤ (n-m : ℕ) → ((n-m : ℕ):ℝ) ≤ n/(Real.log n)^4 →
      ∀ S ∈ (univ : Finset (Fin n)).powersetCard m, ∀ d : derangements S,
        ((n.factorial : ℝ)^2 / (n-m).factorial) * betterBaseProb 1 d.val.ofSubtype ≤
          (n:ℝ)^2 * ((c n * Real.log (n-m : ℕ) + q n) / (n-m : ℕ))) :
    ComparableUpper := by
  classical
  let δ (n : ℕ) := 4 * (Real.log (Real.log n) / Real.log n)
  have hl : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, Function.comp_def] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).const_mul 4
  have hδp : ∀ᶠ n in atTop, 0 ≤ δ n := by
    filter_upwards [hl.eventually_ge_atTop 1] with n hn
    exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hn) (by linarith))
  have hpow : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(δ n) = (Real.log n)^4 ∧ 2 ≤ (Real.log n)^4 := by
    filter_upwards [hl.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)] with n hn hn₀
    have hp : 0 < Real.log n := by linarith
    constructor
    · rw [Real.rpow_def_of_pos (by exact_mod_cast hn₀), ← Real.exp_log (pow_pos hp 4), Real.log_pow]
      congr 1
      dsimp [δ]
      field_simp
    · calc (2 : ℝ) ≤ 2^4 := by norm_num
           _ ≤ (Real.log n)^4 := pow_le_pow_left₀ (by norm_num) hn _
  let C n := comparableCentralMovedSet n ((n:ℝ)^(δ n))
  apply comparableUpper_of_movedMass_radial_envelope (S := C) (c := c) (q := q) ?_ hpos hc hq
    (comparableMovedExterior_vanishes hδ hδp)
  · filter_upwards [hsharp,hpow] with n h hpow
    intro m hm
    obtain ⟨hi,hlt,hlo,hhi,_⟩ := centralMoved_mem_bounds (hpow.1 ▸ hpow.2) hm
    rw [hpow.1] at hlo hhi
    refine (comparableMovedMass_le_of_fixedLabel hlt.le (h m hi hlt hlo hhi)).trans_eq ?_
    ring
  · filter_upwards [hpow] with n ht
    refine ⟨fun _ hh ↦ (mem_filter.mp hh).1,fun m hm ↦ ?_⟩
    have hb := centralMoved_mem_bounds (ht.1 ▸ ht.2) hm
    exact ⟨hb.2.1,hb.2.2.2.2⟩

end StableMatchingRefutation
