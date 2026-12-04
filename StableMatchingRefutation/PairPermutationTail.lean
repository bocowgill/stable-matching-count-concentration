module

public import StableMatchingRefutation.PairPermutation
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exceptional relative-permutation labels

The lower-tail estimate adapts LennonPittel/ShortCycleChebyshev.lean and
LennonPittel/TwoStableOrientationCounting.lean. The covered-label upper tail
uses the weighted first moment.
-/

@[expose] public section

open Equiv Finset Filter
open scoped BigOperators Topology
namespace StableMatchingRefutation.PairPermutation

/-- The harmonic sum over allowed nontrivial cycle lengths is at most `log L`. -/
theorem shortCycleHarmonic_le_log (k L : ℕ) (hL : 2 ≤ L) :
    (∑ j ∈ Finset.Icc 2 (min L k), (1 : ℝ) / j) ≤ Real.log (L : ℝ) := by
  have h₁ : 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have he : (Finset.Icc 1 L).erase 1 = Finset.Icc 2 L := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hh := harmonic_le_one_add_log L
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  rw [← Finset.sum_erase_add (Finset.Icc 1 L) (fun j ↦ (j : ℝ)⁻¹) h₁, he,
    Nat.cast_one, inv_one] at hh
  calc
    _ ≤ ∑ j ∈ Finset.Icc 2 L, (1 : ℝ) / j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans (min_le_left _ _)⟩)
        (fun j _ _ ↦ by positivity)
    _ ≤ _ := by
      simp only [one_div]
      linarith only [hh]

open scoped Classical in
/-- A finite uniform count falls below a threshold separated from its mean
only on a fraction controlled by its variance. -/
theorem finiteCountChebyshev_below {α : Type*} [Fintype α] [Nonempty α]
    (C : α → ℕ) {H T : ℝ} (hT : T < H)
    (hmean : (∑ i, (C i : ℝ)) = (Fintype.card α : ℝ) * H)
    (hpair : (∑ i, (C i : ℝ) * ((C i : ℝ) - 1)) ≤ (Fintype.card α : ℝ) * H ^ 2) :
    ((univ.filter (fun i ↦ (C i : ℝ) < T)).card : ℝ) / (Fintype.card α : ℝ) ≤
      H / (H - T) ^ 2 := by
  let S := univ.filter (fun i ↦ (C i : ℝ) < T)
  have hs : (∑ i, ((C i : ℝ) - H) ^ 2) ≤ (Fintype.card α : ℝ) * H := by
    calc
      _ = ∑ i, ((C i : ℝ) * ((C i : ℝ) - 1) + (C i : ℝ) -
          2 * H * (C i : ℝ) + H ^ 2) := sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, (C i : ℝ) * ((C i : ℝ) - 1)) + (∑ i, (C i : ℝ)) -
          2 * H * (∑ i, (C i : ℝ)) + (Fintype.card α : ℝ) * H ^ 2 := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by rw [hmean]; nlinarith only [hpair]
  have ht : (S.card : ℝ) * (H - T) ^ 2 ≤ (Fintype.card α : ℝ) * H := by
    calc
      _ = ∑ i ∈ S, (H - T) ^ 2 := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ((C i : ℝ) - H) ^ 2 := by
        refine sum_le_sum fun i hi ↦ ?_
        have hci := (mem_filter.mp hi).2
        rw [show ((C i : ℝ) - H) ^ 2 = (H - (C i : ℝ)) ^ 2 by ring]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hT.le) (sub_le_sub_left hci.le H) 2
      _ ≤ ∑ i, ((C i : ℝ) - H) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ _ := hs
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (div_le_div_iff₀ hc (pow_pos (sub_pos.mpr hT) _)).mpr (by simpa [mul_comm] using ht)

private theorem log_sub_one_le_shortCycleHarmonic {k L : ℕ} (hL : 2 ≤ L) (hk : L ≤ k) :
    Real.log (L : ℝ) - 1 ≤ ∑ j ∈ Icc 2 (min L k), (1 : ℝ) / j := by
  have h₁ : 1 ∈ Icc 1 L := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have he : (Icc 1 L).erase 1 = Icc 2 L := by
    ext j
    simp only [mem_erase, mem_Icc]
    omega
  have hh := log_le_harmonic_floor (L : ℝ) (by positivity)
  rw [Nat.floor_natCast] at hh
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  rw [← sum_erase_add (Icc 1 L) (fun j ↦ (j : ℝ)⁻¹) h₁, he, Nat.cast_one, inv_one] at hh
  rw [min_eq_left hk]
  simpa only [one_div] using (sub_le_iff_le_add.mpr hh)


open scoped Classical in
/-- At most a fraction `400 / log L` of permutations have too few short cycles. -/
theorem fewShortCycles_fraction_le {k L : ℕ} (hL : 2 ≤ L) (hk : L ≤ k)
    (hlog : 20 ≤ Real.log (L : ℝ)) :
    ((univ.filter (fun σ : Perm (Fin k) ↦
      (shortCycleCount L σ : ℝ) < (9 / 10 : ℝ) * Real.log (L : ℝ))).card : ℝ) /
      (k.factorial : ℝ) ≤ 400 / Real.log (L : ℝ) := by
  classical
  let H := ∑ j ∈ Icc 2 (min L k), (1 : ℝ) / j
  let ell := Real.log (L : ℝ)
  let T := (9 / 10 : ℝ) * ell
  have hl : 0 < ell := by linarith
  have hHlo : ell - 1 ≤ H := log_sub_one_le_shortCycleHarmonic hL hk
  have hHhi : H ≤ ell := shortCycleHarmonic_le_log k L hL
  have hgap : ell / 20 ≤ H - T := by dsimp [T]; linarith
  have hT : T < H := by linarith
  have hc : Fintype.card (Perm (Fin k)) = k.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  have h := finiteCountChebyshev_below (shortCycleCount L) hT
    (by rw [hc]; exact sum_shortCycleCount k L)
    (by rw [hc]; exact sum_shortCycleCount_mul_sub_one_le k L)
  rw [hc] at h
  have hbound : H / (H - T) ^ 2 ≤ 400 / ell := calc
    _ ≤ ell / (H - T) ^ 2 :=
      div_le_div_of_nonneg_right hHhi (sq_nonneg _)
    _ ≤ ell / (ell / 20) ^ 2 :=
      div_le_div_of_nonneg_left hl.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hgap 2)
    _ = _ := by field_simp; ring
  exact h.trans hbound

open scoped Classical in
/-- Markov bound for the total number of labels on short cycles. -/
theorem manyShortCycleLabels_fraction_le {k L : ℕ} (hL : 1 ≤ L) (hk : L ≤ k) :
    ((univ.filter (fun σ : Perm (Fin k) ↦ L ^ 2 < shortCycleLabels L σ)).card : ℝ) /
      (k.factorial : ℝ) ≤ 1 / (L : ℝ) := by
  let S := univ.filter (fun σ : Perm (Fin k) ↦ L ^ 2 < shortCycleLabels L σ)
  have hsum : (S.card : ℝ) * (L : ℝ) ^ 2 ≤ (k.factorial : ℝ) * (L : ℝ) := calc
    _ = ∑ _σ ∈ S, (L : ℝ) ^ 2 := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ σ ∈ S, (shortCycleLabels L σ : ℝ) := by
      refine sum_le_sum fun σ hσ ↦ ?_
      exact_mod_cast (show L ^ 2 < shortCycleLabels L σ from (mem_filter.mp hσ).2).le
    _ ≤ ∑ σ, (shortCycleLabels L σ : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
    _ = _ := sum_shortCycleLabels k L hk hL
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le L 1) (by positivity)
  have hLp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  change (S.card : ℝ) / _ ≤ _
  apply (div_le_div_iff₀ (by positivity) hLp).2
  rw [one_mul]
  apply le_of_mul_le_mul_right (a := (L : ℝ)) _ hLp
  simpa only [pow_two, mul_assoc] using hsum

/-- A cycle type failing at least one test in equation (goodlabels). -/
def BadLabelType (L : ℕ) (t : Multiset ℕ) : Prop :=
  ((t.filter (· ≤ L)).card : ℝ) < (9 / 10 : ℝ) * Real.log (L : ℝ) ∨
    L ^ 2 < (t.filter (· ≤ L)).sum

open scoped Classical in
/-- The exceptional permutations, optionally further restricted by a predicate. -/
noncomputable def badLabelPermutations (k L : ℕ) (P : Perm (Fin k) → Prop) :
    Finset (Perm (Fin k)) :=
  univ.filter fun σ ↦ BadLabelType L σ.cycleType ∧ P σ

/-- The concrete bound on the exceptional fraction, independent of the number of labels. -/
noncomputable def badLabelBound (L : ℕ) : ℝ := 400 / Real.log (L : ℝ) + 1 / (L : ℝ)

/-- The unrestricted exceptional fraction, or any subcount with the same denominator,
is bounded by the sum of the Chebyshev and Markov estimates. -/
theorem badLabelFraction_le {k L : ℕ} (hL : 2 ≤ L) (hk : L ≤ k)
    (hlog : 20 ≤ Real.log (L : ℝ)) (P : Perm (Fin k) → Prop) :
    ((badLabelPermutations k L P).card : ℝ) / (k.factorial : ℝ) ≤ badLabelBound L := by
  classical
  let A := univ.filter (fun σ : Perm (Fin k) ↦
    (shortCycleCount L σ : ℝ) < (9 / 10 : ℝ) * Real.log (L : ℝ))
  let B := univ.filter (fun σ : Perm (Fin k) ↦ L ^ 2 < shortCycleLabels L σ)
  have hsub : badLabelPermutations k L P ⊆ A ∪ B := by
    intro σ hσ
    obtain ⟨h, -⟩ := (mem_filter.mp hσ).2
    apply mem_union.mpr
    rcases h with ha | hb
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, ha⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, (shortCycleLabels_eq_sum_filter L σ).symm ▸ hb⟩)
  have hc : (badLabelPermutations k L P).card ≤ A.card + B.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  calc
    _ ≤ ((A.card : ℝ) + (B.card : ℝ)) / k.factorial :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = (A.card : ℝ) / k.factorial + (B.card : ℝ) / k.factorial := add_div _ _ _
    _ ≤ _ := add_le_add (fewShortCycles_fraction_le hL hk hlog)
      (manyShortCycleLabels_fraction_le (by omega) hk)

/-- The number of bad derangements is bounded in units of `k!`, not of the derangement count. -/
theorem badDerangements_card_le {k L : ℕ} (hL : 2 ≤ L) (hk : L ≤ k)
    (hlog : 20 ≤ Real.log (L : ℝ)) :
    ((badLabelPermutations k L (fun σ ↦ ∀ i, σ i ≠ i)).card : ℝ) ≤
      badLabelBound L * (k.factorial : ℝ) :=
  (div_le_iff₀ (by positivity)).mp (badLabelFraction_le hL hk hlog _)

/-- The majorant tends to zero with the cutoff. -/
theorem tendsto_badLabelBound : Tendsto badLabelBound atTop (𝓝 0) := by
  have hnat : Tendsto (fun L : ℕ ↦ (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hnat
  have h₁ : Tendsto (fun L : ℕ ↦ 400 / Real.log (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h₂ : Tendsto (fun L : ℕ ↦ 1 / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  change Tendsto (fun L : ℕ ↦ 400 / Real.log (L : ℝ) + 1 / (L : ℝ)) atTop (𝓝 0)
  simpa only [add_zero] using h₁.add h₂

/-- Uniform little-o along arbitrary sizes and arbitrary restrictions. -/
theorem tendsto_badLabelFraction (k : ℕ → ℕ) (P : ∀ L, Perm (Fin (k L)) → Prop)
    (hk : ∀ᶠ L in atTop, L ≤ k L) :
    Tendsto (fun L ↦ ((badLabelPermutations (k L) L (P L)).card : ℝ) / (k L).factorial)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_badLabelBound
  · exact Filter.Eventually.of_forall fun _ ↦ by positivity
  · have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 20
    filter_upwards [eventually_ge_atTop 2, hk, hlog] with L hL hkL hx
    exact badLabelFraction_le hL hkL hx _

/-- Both positive label tests of the manuscript's equation (goodlabels). -/
def GoodLabelType (L : ℕ) (t : Multiset ℕ) : Prop :=
  (9 / 10 : ℝ) * Real.log (L : ℝ) ≤ ((t.filter (· ≤ L)).card : ℝ) ∧
    (t.filter (· ≤ L)).sum ≤ L ^ 2

theorem badLabelType_iff_not_goodLabelType (L : ℕ) (t : Multiset ℕ) :
    BadLabelType L t ↔ ¬ GoodLabelType L t := by
  simp only [BadLabelType, GoodLabelType, not_and_or, not_le]

/-- The same estimate in the extended nonnegative-real subtype-cardinality form
used by labeled-pair orientation counts. -/
theorem badLabelType_fraction_ennreal {k L : ℕ} (hL : 2 ≤ L) (hk : L ≤ k)
    (hlog : 20 ≤ Real.log (L : ℝ)) :
    (Nat.card {σ : Perm (Fin k) // BadLabelType L σ.cycleType} : ENNReal) /
      k.factorial ≤ ENNReal.ofReal (badLabelBound L) := by
  classical
  have h := ENNReal.ofReal_le_ofReal (badLabelFraction_le hL hk hlog (fun _ ↦ True))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [badLabelPermutations, and_true] using h

end StableMatchingRefutation.PairPermutation
