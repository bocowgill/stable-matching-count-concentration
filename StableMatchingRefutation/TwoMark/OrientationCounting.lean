module

public import StableMatchingRefutation.TwoMark.PairEnvelopeOrientation
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Finset.Powerset

/-!
# Counting labeled two-matching orientations

Fix the sizes of an ordered cycle partition of the relative permutation.
One matching, the two disjoint sets of men, and two permutations on these
sets determine the full labeled data. The permutations have no fixed
points. Keeping their cycle-type restrictions makes a rare uniform cycle
event reduce the same labeling envelope.
-/

@[expose] public section

open Equiv Equiv.Perm Finset StableMarriage
open scoped BigOperators ENNReal

namespace StableMatchingRefutation

variable {n : ℕ}

theorem disjoint_worsePartnerMen (p : Profile n) (μ ν : Matching n) :
    Disjoint (worsePartnerMen p μ ν) (worsePartnerMen p ν μ) := by
  refine Finset.disjoint_left.mpr fun m hm hm' ↦ ?_
  exact (Finset.mem_filter.mp hm).2.not_gt (Finset.mem_filter.mp hm').2

theorem union_worsePartnerMen_eq_support (p : Profile n) (μ ν : Matching n) :
    worsePartnerMen p μ ν ∪ worsePartnerMen p ν μ = (relativeMenPermutation μ ν).support := by
  ext m
  simp only [worsePartnerMen, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.Perm.mem_support, relativeMenPermutation, Equiv.trans_apply, ← ne_iff_lt_or_gt]
  rw [(p.manRank m).injective.ne_iff]
  exact ne_comm.trans (not_congr ν.symm_apply_eq).symm

namespace LabeledPairOrientation

variable {μ ν : Matching n} {U V : Finset (Fin n)}

/-- The relative permutation restricted to the first orientation. -/
def leftPerm (h : LabeledPairOrientation μ ν U V) : Perm U :=
  (relativeMenPermutation μ ν).subtypePerm h.preserves_left

/-- The relative permutation restricted to the second orientation. -/
def rightPerm (h : LabeledPairOrientation μ ν U V) : Perm V :=
  (relativeMenPermutation μ ν).subtypePerm h.preserves_right

theorem leftPerm_apply_ne (h : LabeledPairOrientation μ ν U V) (i : U) :
    h.leftPerm i ≠ i := by
  intro he
  apply mem_support.mp (h.union_support ▸ mem_union_left V i.property)
  exact congrArg Subtype.val he

theorem rightPerm_apply_ne (h : LabeledPairOrientation μ ν U V) (i : V) :
    h.rightPerm i ≠ i := by
  intro he
  apply mem_support.mp (h.union_support ▸ mem_union_right U i.property)
  exact congrArg Subtype.val he

end LabeledPairOrientation

/-- Ordered disjoint side choices of sizes u and v. -/
abbrev OrientationSideChoices (n u v : ℕ) :=
  Σ U : ↥((univ : Finset (Fin n)).powersetCard u), ↥(U.valᶜ.powersetCard v)

theorem card_orientationSideChoices (n u v : ℕ) :
    Nat.card (OrientationSideChoices n u v) = n.choose u * (n - u).choose v := by
  rw [Nat.card_sigma]
  have hcard (U : ↥((univ : Finset (Fin n)).powersetCard u)) : U.val.card = u :=
    (mem_powersetCard.mp U.property).2
  simp only [Nat.card_eq_finsetCard, card_powersetCard, card_compl, Fintype.card_fin, hcard,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
  rfl

/-- Derangements on k labels whose cycle types satisfy P. -/
abbrev RestrictedOrientationPerm (k : ℕ) (P : Multiset ℕ → Prop) :=
  {f : Perm (Fin k) // (∀ i, f i ≠ i) ∧ P f.cycleType}

/-- The labeled two-matching data with ordered orientations and cycle-type tests. -/
abbrev LabeledOrientationPairs (n u v : ℕ) (P Q : Multiset ℕ → Prop) :=
  {z : (Matching n × Matching n) × (Finset (Fin n) × Finset (Fin n)) //
    ∃ h : LabeledPairOrientation z.1.1 z.1.2 z.2.1 z.2.2,
      z.2.1.card = u ∧ z.2.2.card = v ∧ P h.leftPerm.cycleType ∧ Q h.rightPerm.cycleType}

private noncomputable def relabelOrientationSide {k : ℕ} {S : Finset (Fin n)}
    (hS : S.card = k) : Fin k ≃ S :=
  Fintype.equivOfCardEq (by simp [hS])

private theorem cycleType_ofSubtype_finset {S : Finset (Fin n)} (p : Perm S) :
    p.ofSubtype.cycleType = p.cycleType :=
  cycleType_ofSubtype (g := p)

private theorem relabelSide_cycleType {k : ℕ} {S : Finset (Fin n)}
    (e : Fin k ≃ S) (p : Perm S) : (e.permCongr.symm p).cycleType = p.cycleType := by
  rw [← cycleType_extendDomain e]
  change (ofSubtype (e.permCongr (e.permCongr.symm p))).cycleType = _
  rw [e.permCongr.apply_symm_apply, cycleType_ofSubtype_finset]

private theorem relabelSide_apply_ne {k : ℕ} {S : Finset (Fin n)}
    (e : Fin k ≃ S) {p : Perm S} (hp : ∀ i, p i ≠ i) (j : Fin k) :
    e.permCongr.symm p j ≠ j := by
  intro he
  apply hp (e j)
  simpa only [Equiv.permCongr_symm_apply, Equiv.apply_symm_apply] using congrArg e he

/-- One matching, the two side sets, and the two restricted derangements
encode the labeled ordered pair and its orientation without loss. -/
@[no_expose]
noncomputable def labeledOrientationPairsEmbedding (n u v : ℕ) (P Q : Multiset ℕ → Prop) :
    LabeledOrientationPairs n u v P Q ↪
      Matching n × OrientationSideChoices n u v ×
        RestrictedOrientationPerm u P × RestrictedOrientationPerm v Q := by
  let encode (z : LabeledOrientationPairs n u v P Q) :
      Matching n × OrientationSideChoices n u v ×
        RestrictedOrientationPerm u P × RestrictedOrientationPerm v Q := by
    let h := z.property.choose
    have hU := z.property.choose_spec.1
    have hV := z.property.choose_spec.2.1
    have hP := z.property.choose_spec.2.2.1
    have hQ := z.property.choose_spec.2.2.2
    let eU := relabelOrientationSide hU
    let eV := relabelOrientationSide hV
    exact ⟨z.val.1.1, ⟨⟨z.val.2.1, mem_powersetCard.mpr ⟨subset_univ _, hU⟩⟩,
      ⟨z.val.2.2, mem_powersetCard.mpr
        ⟨fun _ hi ↦ mem_compl.mpr fun hU' ↦ disjoint_left.mp h.disjoint hU' hi, hV⟩⟩⟩,
      ⟨eU.permCongr.symm h.leftPerm, relabelSide_apply_ne eU h.leftPerm_apply_ne,
        (relabelSide_cycleType eU h.leftPerm).symm ▸ hP⟩,
      ⟨eV.permCongr.symm h.rightPerm, relabelSide_apply_ne eV h.rightPerm_apply_ne,
        (relabelSide_cycleType eV h.rightPerm).symm ▸ hQ⟩⟩
  refine ⟨encode, ?_⟩
  rintro ⟨⟨⟨μ, ν⟩, U, V⟩, hz⟩ ⟨⟨⟨μ', ν'⟩, U', V'⟩, hw⟩ he
  have hμ : μ = μ' := congrArg (fun z ↦ z.1) he
  have hU : U = U' := congrArg (fun z ↦ z.2.1.1.val) he
  have hV : V = V' := congrArg (fun z ↦ z.2.1.2.val) he
  subst μ' U' V'
  have hleft : hz.choose.leftPerm = hw.choose.leftPerm := by
    have hp := congrArg (fun z ↦ z.2.2.1.val) he
    exact (relabelOrientationSide hz.choose_spec.1).permCongr.symm.injective hp
  have hright : hz.choose.rightPerm = hw.choose.rightPerm := by
    have hp := congrArg (fun z ↦ z.2.2.2.val) he
    exact (relabelOrientationSide hz.choose_spec.2.1).permCongr.symm.injective hp
  have hrel : relativeMenPermutation μ ν = relativeMenPermutation μ ν' := by
    apply Equiv.ext
    intro i
    by_cases hiU : i ∈ U
    · exact congrArg (fun f : Perm U ↦ (f ⟨i, hiU⟩).val) hleft
    by_cases hiV : i ∈ V
    · exact congrArg (fun f : Perm V ↦ (f ⟨i, hiV⟩).val) hright
    have hi : i ∉ U ∪ V := fun h ↦ (mem_union.mp h).elim hiU hiV
    exact (notMem_support.mp (hz.choose.union_support ▸ hi)).trans
      (notMem_support.mp (hw.choose.union_support ▸ hi)).symm
  have hνsymm : ν.symm = ν'.symm := by
    apply Equiv.ext
    intro i
    simpa only [relativeMenPermutation, Equiv.trans_apply, Equiv.apply_symm_apply] using
      congrArg (fun f : Matching n ↦ f (μ.symm i)) hrel
  have hν : ν = ν' := congrArg Equiv.symm hνsymm
  exact Subtype.ext (congrArg (fun m ↦ ((μ, m), U, V)) hν)

/-- The labeled-pair count with arbitrary invariant tests on the cycle types. -/
theorem card_labeledOrientationPairs_le (n u v : ℕ) (P Q : Multiset ℕ → Prop) :
    Nat.card (LabeledOrientationPairs n u v P Q) ≤
      n.factorial * (n.choose u * (n - u).choose v) *
        (Nat.card (RestrictedOrientationPerm u P) * Nat.card (RestrictedOrientationPerm v Q)) := by
  have h := Nat.card_le_card_of_injective _ (labeledOrientationPairsEmbedding n u v P Q).injective
  refine h.trans_eq ?_
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, card_orientationSideChoices,
    Nat.card_eq_fintype_card (α := Matching n)]
  simp only [Matching, Fintype.card_perm, Fintype.card_fin, mul_assoc]

private theorem orientationChoices_mul_factorials {n u v : ℕ} :
    (n.choose u * (n - u).choose v) * u.factorial * v.factorial =
      n.descFactorial (u + v) := by
  calc
    _ = ((n - u).choose v * v.factorial) * (n.choose u * u.factorial) := by ring
    _ = (n - u).descFactorial v * n.descFactorial u := by
      simp only [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    _ = _ := by
      simpa only [Nat.add_sub_cancel_left] using
        (Nat.descFactorial_mul_descFactorial (n := n) (Nat.le_add_right u v))

/-- The factorial envelope with both cycle-type tests paid as derangement
fractions relative to uniform permutations. -/
theorem card_labeledOrientationPairs_real_le {n u v : ℕ} (h : u + v ≤ n)
    (P Q : Multiset ℕ → Prop) :
    (Nat.card (LabeledOrientationPairs n u v P Q) : ℝ) ≤
      ((n.factorial : ℝ) ^ 2 / (n - u - v).factorial) *
        ((Nat.card (RestrictedOrientationPerm u P) : ℝ) / u.factorial) *
          ((Nat.card (RestrictedOrientationPerm v Q) : ℝ) / v.factorial) := by
  have hdesc : (n.factorial : ℝ) / (n - u - v).factorial =
      (n.descFactorial (u + v) : ℝ) := by
    apply (div_eq_iff (by positivity)).mpr
    rw [← Nat.sub_add_eq, mul_comm]
    exact_mod_cast (Nat.factorial_mul_descFactorial h).symm
  have hc : (n.choose u : ℝ) * (n - u).choose v * u.factorial * v.factorial =
      (n.descFactorial (u + v) : ℝ) := by exact_mod_cast orientationChoices_mul_factorials
  calc
    _ ≤ (n.factorial : ℝ) * ((n.choose u : ℝ) * (n - u).choose v) *
        ((Nat.card (RestrictedOrientationPerm u P) : ℝ) *
          Nat.card (RestrictedOrientationPerm v Q)) := by
      exact_mod_cast card_labeledOrientationPairs_le n u v P Q
    _ = _ := by
      rw [pow_two, mul_div_assoc, hdesc, ← hc]
      field_simp

/-- Unrestricted uniform permutation mass of the cycle-type condition. -/
noncomputable def orientationCycleTypeFraction (k : ℕ) (P : Multiset ℕ → Prop) : ℝ≥0∞ :=
  (Nat.card {f : Perm (Fin k) // P f.cycleType} : ℝ≥0∞) / k.factorial

/-- Dropping the derangement restriction gives the desired uniform fraction,
without changing the factorial envelope or losing the cycle-type test. -/
theorem card_labeledOrientationPairs_le_cycleTypeFractions {n u v : ℕ} (h : u + v ≤ n)
    (P Q : Multiset ℕ → Prop) :
    (Nat.card (LabeledOrientationPairs n u v P Q) : ℝ≥0∞) ≤
      ((n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial) *
        orientationCycleTypeFraction u P * orientationCycleTypeFraction v Q := by
  let B (k : ℕ) (F : Multiset ℕ → Prop) := Nat.card {f : Perm (Fin k) // F f.cycleType}
  have hB (k : ℕ) (F : Multiset ℕ → Prop) : Nat.card (RestrictedOrientationPerm k F) ≤ B k F :=
    Nat.card_le_card_of_injective (fun f : RestrictedOrientationPerm k F ↦ ⟨f.val, f.property.2⟩)
      (fun _ _ he ↦ Subtype.ext (congrArg (fun f : {f : Perm (Fin k) // F f.cycleType} ↦ f.val) he))
  have hr := card_labeledOrientationPairs_real_le h P Q
  have ht : (Nat.card (LabeledOrientationPairs n u v P Q) : ℝ) ≤
      ((n.factorial : ℝ) ^ 2 / (n - u - v).factorial) *
        ((B u P : ℝ) / u.factorial) * ((B v Q : ℝ) / v.factorial) := by
    refine hr.trans ?_
    gcongr
    · exact_mod_cast hB u P
    · exact_mod_cast hB v Q
  have he := ENNReal.ofReal_le_ofReal ht
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)] at he
  simpa only [ENNReal.ofReal_natCast, orientationCycleTypeFraction, B] using he

@[simp]
theorem orientationCycleTypeFraction_true (k : ℕ) :
    orientationCycleTypeFraction k (fun _ ↦ True) = 1 := by
  unfold orientationCycleTypeFraction
  have e : {f : Perm (Fin k) // True} ≃ Perm (Fin k) :=
    Equiv.subtypeUnivEquiv (fun _ ↦ trivial)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top _)

/-- The unrestricted count for fixed orientation sizes. -/
theorem card_labeledOrientationPairs_unrestricted_le {n u v : ℕ} (h : u + v ≤ n) :
    (Nat.card (LabeledOrientationPairs n u v (fun _ ↦ True) (fun _ ↦ True)) : ℝ≥0∞) ≤
      (n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial := by
  simpa only [orientationCycleTypeFraction_true, mul_one] using
    card_labeledOrientationPairs_le_cycleTypeFractions h (fun _ ↦ True) (fun _ ↦ True)

/-- When a moved man prefers the first matching, his first wife prefers her
partner in the second matching, by stability of the second matching. -/
theorem womanRank_second_lt_first_of_worsePartnerMen {p : Profile n} {μ ν : Matching n}
    (hν : IsStable p ν) {i : Fin n} (hi : i ∈ worsePartnerMen p ν μ) :
    p.womanRank (μ i) (ν.symm (μ i)) < p.womanRank (μ i) i := by
  have hm := (mem_filter.mp hi).2
  have hne : ν i ≠ μ i := fun h ↦ hm.ne (congrArg (p.manRank i) h).symm
  have hj : ν.symm (μ i) ≠ i := fun h ↦ hne (ν.symm_apply_eq.mp h).symm
  refine lt_of_le_of_ne (le_of_not_gt ?_) ((p.womanRank (μ i)).injective.ne hj)
  exact fun h ↦ hν i (μ i) ⟨hne, hm, h⟩

private theorem relativeMenPermutation_maps_worsePartnerMen {p : Profile n} {μ ν : Matching n}
    (hμ : IsStable p μ) (hν : IsStable p ν) {i : Fin n} (hi : i ∈ worsePartnerMen p ν μ) :
    relativeMenPermutation μ ν i ∈ worsePartnerMen p ν μ := by
  let j := ν.symm (μ i)
  have hνj : ν j = μ i := ν.apply_symm_apply _
  have hw : p.womanRank (μ i) j < p.womanRank (μ i) i :=
    womanRank_second_lt_first_of_worsePartnerMen hν hi
  have hμj : μ j ≠ ν j := by
    intro h
    have hj : j = i := μ.injective (h.trans hνj)
    exact hw.ne (congrArg (p.womanRank (μ i)) hj)
  refine mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (le_of_not_gt ?_)
    ((p.manRank j).injective.ne hμj)⟩
  intro h
  exact hμ j (μ i) ⟨fun h' ↦ hμj (h'.trans hνj.symm), hνj ▸ h,
    by simpa only [Equiv.symm_apply_apply] using hw⟩

private theorem perm_mem_iff_of_maps_finset (f : Matching n) (S : Finset (Fin n))
    (hf : ∀ i ∈ S, f i ∈ S) (i : Fin n) : f i ∈ S ↔ i ∈ S := by
  have he : S.image f = S := eq_of_subset_of_card_le (by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    exact hf k hk) ((card_image_of_injective S f.injective).ge)
  refine ⟨fun h ↦ ?_, hf i⟩
  obtain ⟨k, hk, heq⟩ := mem_image.mp (he.symm ▸ h)
  exact f.injective heq ▸ hk

/-- Any two stable matchings determine a labeled orientation, not just the
ones obtained by the shared-switch toggle. -/
theorem labeledPairOrientation_of_stable {p : Profile n} {μ ν : Matching n}
    (hμ : IsStable p μ) (hν : IsStable p ν) :
    LabeledPairOrientation μ ν (worsePartnerMen p μ ν) (worsePartnerMen p ν μ) := by
  have hright := perm_mem_iff_of_maps_finset (relativeMenPermutation μ ν) (worsePartnerMen p ν μ)
    (fun _ hi ↦ relativeMenPermutation_maps_worsePartnerMen hμ hν hi)
  have hleft' := perm_mem_iff_of_maps_finset (relativeMenPermutation ν μ) (worsePartnerMen p μ ν)
    (fun _ hi ↦ relativeMenPermutation_maps_worsePartnerMen hν hμ hi)
  refine ⟨disjoint_worsePartnerMen p μ ν, union_worsePartnerMen_eq_support p μ ν, ?_, hright⟩
  intro i
  have hi := hleft' (relativeMenPermutation μ ν i)
  have he : relativeMenPermutation ν μ (relativeMenPermutation μ ν i) = i := by
    simp only [relativeMenPermutation, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]
  rw [he] at hi
  exact hi.symm

/-- The labeled orientation of any stable pair with specified sizes. -/
def labeledOrientationPairOfStable {p : Profile n} {μ ν : Matching n} {u v : ℕ}
    (hμ : IsStable p μ) (hν : IsStable p ν)
    (hu : (worsePartnerMen p μ ν).card = u) (hv : (worsePartnerMen p ν μ).card = v) :
    LabeledOrientationPairs n u v (fun _ ↦ True) (fun _ ↦ True) :=
  ⟨((μ, ν), worsePartnerMen p μ ν, worsePartnerMen p ν μ),
    labeledPairOrientation_of_stable hμ hν, hu, hv, trivial, trivial⟩

end StableMatchingRefutation
