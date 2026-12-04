module

public import StableMatchingRefutation.ComparablePolar
public import StableMatchingRefutation.TwoMark.PairDensity

/-! # Exact change of ordered spouse scores to minima and gaps

After subtracting the better partner score from the other partner score,
the upper cube face becomes the constraint minimum + gap ≤ 1. We retain that
constraint, including for the subsequent change to polar coordinates.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace StableMatchingRefutation
namespace ComparablePolar

/-- Upper faces remaining after the shear. Nonnegativity is in the orthant measure. -/
def gapCut {n : ℕ} {κ : Type*} (owner : κ → Fin n) :
    Set ((Fin n → ℝ) × (κ → ℝ)) :=
  {p | (∀ i, p.1 i ≤ 1) ∧ (∀ j, p.1 (owner j) + p.2 j ≤ 1)}

theorem measurableSet_gapCut {n : ℕ} {κ : Type*} [Fintype κ] (owner : κ → Fin n) :
    MeasurableSet (gapCut owner) := by
  apply MeasurableSet.inter
  · change MeasurableSet {p : (Fin n → ℝ) × (κ → ℝ) | ∀ i, p.1 i ≤ 1}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  · change MeasurableSet {p : (Fin n → ℝ) × (κ → ℝ) | ∀ j, p.1 (owner j) + p.2 j ≤ 1}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const

private def posArray (ι : Type*) : Set (ι → ℝ) := {p | ∀ i, 0 ≤ p i}

private def C (ι : Type*) : Set (ι → ℝ) := univ.pi fun _ ↦ Icc 0 1

private theorem unitCubeLaw (ι : Type*) [Fintype ι] :
    pairUnitArrayLaw ι = (volume : Measure (ι → ℝ)).restrict (C ι) :=
  (Measure.restrict_pi_pi (fun _ : ι ↦ volume) _).symm

private theorem measurableSet_posArray (ι : Type*) [Fintype ι] : MeasurableSet (posArray ι) := by
  unfold posArray
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)

private theorem measurableSet_ordered {n : ℕ} {κ : Type*} [Fintype κ] (owner : κ → Fin n) :
    MeasurableSet (pairOrderedArraySet owner) := by
  unfold pairOrderedArraySet
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun _ ↦ measurableSet_le (by fun_prop) (by fun_prop)

/-- Ordered arrays with the product unit-cube law become Lebesgue measure
on two nonnegative orthants with exactly the upper cube faces in `gapCut`. -/
theorem lintegral_orderedGap {n : ℕ} {κ : Type*} [Fintype κ] (owner : κ → Fin n)
    {f : (Fin n → ℝ) × (κ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in pairOrderedArraySet owner, f (p.1, fun j ↦ p.2 j - p.1 (owner j))
      ∂pairOrderedSpouseLaw n κ) =
    ∫⁻ p in gapCut owner, f p ∂(orthant n).prod
      ((volume : Measure (κ → ℝ)).restrict {z | ∀ j, 0 ≤ z j}) := by
  let Ω := (Fin n → ℝ) × (κ → ℝ)
  let μ := (volume : Measure (Fin n → ℝ)).prod (volume : Measure (κ → ℝ))
  let S := pairOrderedArraySet owner
  let T := C (Fin n) ×ˢ C κ
  let O := posArray (Fin n) ×ˢ posArray κ
  let F : Ω → Ω := fun p ↦ (p.1, p.2 - fun j ↦ p.1 (owner j))
  have hF : MeasurePreserving F μ μ := by
    have hm : Measurable (fun p : Ω ↦ p.2 - fun j ↦ p.1 (owner j)) :=
      measurable_snd.sub (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst)
    exact (MeasurePreserving.id (volume : Measure (Fin n → ℝ))).skew_product hm
      (Filter.Eventually.of_forall fun x ↦ by
        simpa only [sub_eq_add_neg] using
          (measurePreserving_add_right (volume : Measure (κ → ℝ)) (-(fun j ↦ x (owner j)))).map_eq)
  have hset : S ∩ T = F ⁻¹' (gapCut owner ∩ O) := by
    ext p
    change ((∀ j, p.1 (owner j) ≤ p.2 j) ∧ p.1 ∈ C (Fin n) ∧ p.2 ∈ C κ) ↔
      ((∀ i, p.1 i ≤ 1) ∧ (∀ j, p.1 (owner j) + (p.2 j - p.1 (owner j)) ≤ 1)) ∧
      (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j - p.1 (owner j))
    simp only [C, mem_univ_pi, mem_Icc, add_sub_cancel, sub_nonneg]
    constructor
    · rintro ⟨h, hx, hy⟩
      exact ⟨⟨fun i ↦ (hx i).2, fun j ↦ (hy j).2⟩, fun i ↦ (hx i).1, h⟩
    · rintro ⟨⟨hxu, hyu⟩, hxl, h⟩
      exact ⟨h, fun i ↦ ⟨hxl i, hxu i⟩, fun j ↦ ⟨(hxl (owner j)).trans (h j), hyu j⟩⟩
  change (∫⁻ p in S, f (F p) ∂(pairUnitArrayLaw (Fin n)).prod (pairUnitArrayLaw κ)) = _
  rw [unitCubeLaw, unitCubeLaw, Measure.prod_restrict, Measure.restrict_restrict (measurableSet_ordered owner),
    orthant, Measure.prod_restrict, Measure.restrict_restrict (measurableSet_gapCut owner)]
  change (∫⁻ p in S ∩ T, f (F p) ∂μ) = ∫⁻ p in gapCut owner ∩ O, f p ∂μ
  rw [hset]
  exact hF.setLIntegral_comp_preimage
    ((measurableSet_gapCut owner).inter ((measurableSet_posArray _).prod (measurableSet_posArray _))) hf

/-- Relabel just the gap coordinates; no dummy coordinate is added for a common spouse. -/
def restore {n m : ℕ} {κ : Type*} (e : Fin m ≃ κ) (p : Vec n × Vec m) :
    (Fin n → ℝ) × (κ → ℝ) := (p.1, fun j ↦ p.2 (e.symm j))

theorem measurable_restore {n m : ℕ} {κ : Type*} (e : Fin m ≃ κ) :
    Measurable (@restore n m κ e) := by unfold restore; fun_prop

/-- Relabeled score-array orthant integrand with its original cube-cutoff indicator. -/
noncomputable def gapIntegrand {n m : ℕ} {κ : Type*} (owner : κ → Fin n)
    (e : Fin m ≃ κ) (f : (Fin n → ℝ) × (κ → ℝ) → ℝ≥0∞) : Vec n × Vec m → ℝ≥0∞ :=
  (gapCut (owner ∘ e)).indicator (fun p ↦ f (restore e p))

theorem measurable_gapIntegrand {n m : ℕ} {κ : Type*} (owner : κ → Fin n)
    (e : Fin m ≃ κ) {f : (Fin n → ℝ) × (κ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (gapIntegrand owner e f) :=
  (hf.comp (measurable_restore e)).indicator (measurableSet_gapCut _)

/-- Exact change of variables from ordered spouse arrays, indexed by their actual
moved-spouse subtype, to two ordinary orthants with a retained face indicator. -/
theorem lintegral_orderedGap_reindex {n m : ℕ} {κ : Type*} [Fintype κ]
    (owner : κ → Fin n) (e : Fin m ≃ κ) {f : (Fin n → ℝ) × (κ → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p in pairOrderedArraySet owner, f (p.1, fun j ↦ p.2 j - p.1 (owner j))
        ∂pairOrderedSpouseLaw n κ) =
      ∫⁻ p, gapIntegrand owner e f p ∂(orthant n).prod (orthant m) := by
  let T := MeasurableEquiv.arrowCongr' e (.refl ℝ)
  have hT : MeasurePreserving T (pairUnitArrayLaw (Fin m)) (pairUnitArrayLaw κ) :=
    measurePreserving_arrowCongr' _ _ _ _ (fun _ ↦ MeasurePreserving.id unitScoreLaw)
  have hR : MeasurePreserving (@restore n m κ e)
      (pairOrderedSpouseLaw n (Fin m)) (pairOrderedSpouseLaw n κ) :=
    (MeasurePreserving.id (pairUnitArrayLaw (Fin n))).prod hT
  let g (p : (Fin n → ℝ) × (κ → ℝ)) := f (p.1, fun j ↦ p.2 j - p.1 (owner j))
  have hpre : restore e ⁻¹' pairOrderedArraySet owner = pairOrderedArraySet (owner ∘ e) := by
    ext p
    change (∀ j : κ, p.1 (owner j) ≤ p.2 (e.symm j)) ↔ (∀ i : Fin m, p.1 (owner (e i)) ≤ p.2 i)
    exact ⟨fun h i ↦ by simpa using h (e i), fun h j ↦ by simpa using h (e.symm j)⟩
  have hg : Measurable g := hf.comp (by fun_prop)
  rw [← hR.setLIntegral_comp_preimage (measurableSet_ordered owner) hg, hpre]
  unfold gapIntegrand
  rw [lintegral_indicator (measurableSet_gapCut _)]
  refine Eq.trans ?_ (lintegral_orderedGap (owner ∘ e) (hf.comp (measurable_restore e)))
  apply lintegral_congr
  intro p
  dsimp [g, restore]
  simp only [e.apply_symm_apply]

/-- Exact conditional-spouse integral in radial/angular variables, for any
enumeration of the moved gap coordinates. -/
theorem lintegral_orderedGap_polar {n m : ℕ} {κ : Type*} [Fintype κ]
    (hn : 0 < n) (hm : 0 < m) (owner : κ → Fin n) (e : Fin m ≃ κ)
    {f : (Fin n → ℝ) × (κ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in pairOrderedArraySet owner, f (p.1, fun j ↦ p.2 j - p.1 (owner j))
        ∂pairOrderedSpouseLaw n κ) =
      ∫⁻ s in Ioi (0 : ℝ), density n s * ∫⁻ t in Ioi (0 : ℝ), density m t *
        ∫⁻ a, gapIntegrand owner e f (decode s t a) ∂angles n m := by
  rw [lintegral_orderedGap_reindex owner e hf]
  exact lintegral_twoOrthants_density hn hm (measurable_gapIntegrand owner e hf)

end ComparablePolar
end StableMatchingRefutation
