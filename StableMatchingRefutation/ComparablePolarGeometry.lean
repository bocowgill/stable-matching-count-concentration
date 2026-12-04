module

public import StableMatchingRefutation.ComparablePolarRows
public import StableMatchingRefutation.ComparableRowCorrections

/-! # Decoding actual comparable spouse coordinates and moved labels -/

@[expose] public section

open MeasureTheory Set StableMarriage
open scoped ENNReal
namespace StableMatchingRefutation
namespace ComparablePolar

/-- An enumeration of the actual moved women for a moved-men derangement at identity. -/
noncomputable def labelEnumeration {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m)
    (d : derangements S) : Fin m ≃ PairMovedWoman 1 d.val.ofSubtype :=
  (S.orderIsoOfFin hS).toEquiv.trans (Equiv.subtypeEquivRight fun j ↦ by
    change j ∈ S ↔ j ≠ (d.val.ofSubtype)⁻¹ j
    calc
      _ ↔ j ∈ ((d.val.ofSubtype)⁻¹).support := by
        rw [Equiv.Perm.support_inv, support_extend_derangement]
      _ ↔ _ := Equiv.Perm.mem_support.trans ne_comm)

/-- The base matching identifies moved men with moved women. -/
def movedMenEquivWomen {n : ℕ} (μ ν : Matching n) : PairMovedMan μ ν ≃ PairMovedWoman μ ν :=
  μ.subtypeEquiv (fun i ↦ by
    change μ i ≠ ν i ↔ μ.symm (μ i) ≠ ν.symm (μ i)
    rw [μ.symm_apply_apply]
    exact not_congr (eq_comm.trans ν.eq_symm_apply.symm))

/-- The count of moved male rows equals the dimension of the actual gap vector. -/
theorem movedMen_card {n m : ℕ} {μ ν : Matching n} (e : Fin m ≃ PairMovedWoman μ ν) :
    (Finset.univ.filter fun i ↦ μ i ≠ ν i).card = m := by
  rw [← Fintype.card_subtype]
  simpa using Fintype.card_congr ((movedMenEquivWomen μ ν).trans e.symm)

/-- Ordered female thresholds reconstructed at fixed radii and angles. -/
def decodedFemale {n m : ℕ} (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν)
    (s t : ℝ) (a : Vec n × Vec m) : ComparableRows n :=
  comparableFemaleFromGaps μ ν (restore e (decode s t a))

theorem decodedFemale_min {n m : ℕ} (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν)
    (s t : ℝ) (a : Vec n × Vec m) (j : Fin n) :
    (decodedFemale μ ν e s t a j).1 = s * a.1 j := rfl

private theorem gapColumn_off {n m : ℕ} (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν)
    (q : Vec m) (j : Fin n) (hj : μ.symm j = ν.symm j) :
    comparableGapColumn (movedEmbedding e) q j = 0 := by
  unfold comparableGapColumn
  apply Finset.sum_eq_zero
  intro i _
  apply ite_eq_right
  intro hi
  exact (e i).property ((show (e i).val = j from hi) ▸ hj)

/-- The actual worse score is the weighted mixture of the minimum direction and gap direction. -/
theorem decodedFemale_worse {n m : ℕ} (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν)
    {s t : ℝ} (hst : s + t ≠ 0) (a : Vec n × Vec m) (j : Fin n) :
    comparableWorse μ.symm ν.symm j (decodedFemale μ ν e s t a j) =
      (s + t) * comparableMixedDirection (movedEmbedding e) (s / (s+t)) a.1 a.2 j := by
  by_cases hj : μ.symm j = ν.symm j
  · simp only [comparableWorse, ite_eq_left hj, decodedFemale_min, comparableMixedDirection,
      gapColumn_off μ ν e _ j hj, mul_zero, add_zero]
    field_simp
  · let w : PairMovedWoman μ ν := ⟨j,hj⟩
    have he : movedEmbedding e (e.symm w) = j := by
      change (e (e.symm w)).val = j
      simp [w]
    have hc : comparableGapColumn (movedEmbedding e) a.2 j = a.2 (e.symm w) :=
      he ▸ comparableGapColumn_on (movedEmbedding e) a.2 (e.symm w)
    simp only [comparableWorse, ite_eq_right hj, decodedFemale, comparableFemaleFromGaps, dite_eq_left hj,
      restore, decode, comparableMixedDirection, hc]
    change s * a.1 j + t * a.2 (e.symm w) = _
    field_simp
    ring

/-- The retained cube mask ensures both female thresholds lie in the unit interval
and female partner coordinates are correctly ordered at nonnegative radii and angles. -/
theorem decodedFemale_unit {n m : ℕ} (μ ν : Matching n) (e : Fin m ≃ PairMovedWoman μ ν)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (a : Vec n × Vec m)
    (hp : ∀ i, 0 ≤ a.1 i) (hq : ∀ j, 0 ≤ a.2 j)
    (hcut : decode s t a ∈ gapCut (fun i ↦ (e i).val)) (j : Fin n) :
    let y := decodedFemale μ ν e s t a j
    y.1 ∈ Icc (0:ℝ) 1 ∧ y.2 ∈ Icc (0:ℝ) 1 ∧ y.1 ≤ y.2 := by
  have hi : s * a.1 j ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hs (hp j), hcut.1 j⟩
  by_cases hj : μ.symm j ≠ ν.symm j
  · let w : PairMovedWoman μ ν := ⟨j,hj⟩
    have hg : 0 ≤ t * a.2 (e.symm w) := mul_nonneg ht (hq _)
    have hu := hcut.2 (e.symm w)
    change s * a.1 (e (e.symm w)).val + t * a.2 (e.symm w) ≤ 1 at hu
    rw [e.apply_symm_apply] at hu
    simp only [decodedFemale, comparableFemaleFromGaps, dite_eq_left hj, restore, decode]
    exact ⟨hi, ⟨add_nonneg hi.1 hg, hu⟩, le_add_of_nonneg_right hg⟩
  · simpa only [decodedFemale, comparableFemaleFromGaps, dite_eq_right hj, restore, decode] using
      (show s * a.1 j ∈ Icc (0:ℝ) 1 ∧ s * a.1 j ∈ Icc (0:ℝ) 1 ∧ s * a.1 j ≤ s * a.1 j from
        ⟨hi, hi, le_rfl⟩)

/-- Nothing survives the cube cutoff when the total worse score exceeds market size. -/
theorem rowIntegrand_decode_eq_zero_of_size_lt_sum {n m : ℕ} (μ ν : Matching n)
    (e : Fin m ≃ PairMovedWoman μ ν) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (a : Vec n × Vec m) (hp : ∀ i, 0 ≤ a.1 i) (hq : ∀ j, 0 ≤ a.2 j)
    (hp1 : ∑ j, a.1 j = 1) (hq1 : ∑ j, a.2 j = 1) (hbig : (n : ℝ) < s + t) :
    rowIntegrand μ ν e (decode s t a) = 0 := by
  unfold rowIntegrand gapIntegrand
  apply indicator_of_notMem
  intro hcut
  have hst : s + t ≠ 0 := ne_of_gt ((Nat.cast_nonneg n).trans_lt hbig)
  let y := decodedFemale μ ν e s t a
  have hu (j : Fin n) : comparableWorse μ.symm ν.symm j (y j) ≤ 1 := by
    obtain ⟨h₁, h₂, -⟩ := decodedFemale_unit μ ν e hs ht a hp hq hcut j
    unfold comparableWorse
    split <;> first | exact h₁.2 | exact h₂.2
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hu j
  simp only [y, decodedFemale_worse μ ν e hst, ← Finset.mul_sum,
    sum_comparableMixedDirection_eq_one _ _ hp1 hq1, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_one] at hsum
  exact hbig.not_ge hsum

end ComparablePolar
end StableMatchingRefutation
