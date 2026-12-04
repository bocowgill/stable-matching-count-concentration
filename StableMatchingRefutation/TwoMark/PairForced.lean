module

public import StableMatchingRefutation.Cap
public import StableMatchingRefutation.SingleMark.Cycles

/-! # Forced and common cycles at the retained matching

Forced cycles are the short factors of the relative permutation whose supports lie
in the specified worker orientation. A forced cycle becomes exposed at the second
matching if no worker in its support is intercepted. -/

@[expose] public section

open StableMarriage Finset
open Equiv.Perm

namespace StableMatchingRefutation

variable {n : ℕ}

/-- Short relative cycle factors supported by the worker orientation `J`. -/
def forcedShortCycles (A B : Matching n) (J : Finset (Fin n)) (L : ℕ) :
    Finset (Matching n) :=
  (cycleFactorsFinset (A.trans B.symm)).filter fun c ↦ c.support ⊆ J ∧ c.support.card ≤ L

/-- The workers on the forced short factors. -/
def forcedWorkers (A B : Matching n) (J : Finset (Fin n)) (L : ℕ) : Finset (Fin n) :=
  (forcedShortCycles A B J L).biUnion fun c ↦ c.support

/-- The strict rank rectangle of a putative interceptor. -/
def RankInterception (p : Profile n) (A B : Matching n) (i j : Fin n) : Prop :=
  p.manRank i (B i) < p.manRank i j ∧ p.manRank i j < p.manRank i (A i) ∧
    p.womanRank j (A.symm j) < p.womanRank j i ∧ p.womanRank j i < p.womanRank j (B.symm j)

/-- Exposed short cycles supported by workers whose partners agree. -/
noncomputable def backgroundShortCycles (p : Profile n) (A B : Matching n) (L : ℕ) :
    Finset (Matching n) :=
  (shortCycles p B L).filter fun c ↦ _root_.Disjoint c.support (support (A.trans B.symm))

/-- The whole directed rank rectangle is off both spouse edges. -/
theorem RankInterception.off_spouses {p : Profile n} {A B : Matching n} {i j : Fin n}
    (h : RankInterception p A B i j) : A i ≠ j ∧ B i ≠ j :=
  ⟨fun e ↦ h.2.1.ne (congrArg (p.manRank i) e.symm),
   fun e ↦ h.1.ne (congrArg (p.manRank i) e)⟩

/-- Stability at the second mark implies every interceptor is an `A`-unit from `J`. -/
theorem RankInterception.mem_image {p : Profile n} {A B : Matching n} {J : Finset (Fin n)}
    (hB : IsStable p B) (hJ : ∀ i, i ∈ J ↔ p.manRank i (B i) < p.manRank i (A i))
    {i j : Fin n} (hr : RankInterception p A B i j) : j ∈ J.image A := by
  have hy := hr.2.2.1.trans hr.2.2.2
  have hne : B (A.symm j) ≠ j := fun h ↦ hy.ne (congrArg (p.womanRank j)
    (B.eq_symm_apply.mpr h))
  refine Finset.mem_image.mpr ⟨A.symm j, (hJ _).mpr ?_, A.apply_symm_apply j⟩
  rw [A.apply_symm_apply]
  exact lt_of_le_of_ne (le_of_not_gt fun h ↦ hB _ _ ⟨hne, h, hy⟩)
    ((p.manRank _).injective.ne hne)

/-- Every selected cycle is exposed at `B` if the candidate off-spouse cells miss
the interception rectangles. The no-interception assumption ranges only over `H × A(J)`. -/
theorem forcedShortCycles_subset_of_no_interception (p : Profile n) (A B : Matching n)
    (J : Finset (Fin n)) (L : ℕ) (hA : IsStable p A) (hB : IsStable p B)
    (hJ : ∀ i, i ∈ J ↔ p.manRank i (B i) < p.manRank i (A i))
    (hn : ∀ i ∈ forcedWorkers A B J L, ∀ j ∈ J.image A, A i ≠ j → B i ≠ j →
      ¬ RankInterception p A B i j) : forcedShortCycles A B J L ⊆ shortCycles p B L := by
  classical
  intro c hc
  obtain ⟨hf, hj, hL⟩ := mem_filter.mp hc
  obtain ⟨hcyc, hval⟩ := mem_cycleFactorsFinset_iff.mp hf
  refine mem_filter.mpr ⟨mem_univ _, hcyc, hcyc.two_le_card_support, hL, fun i hi ↦ ?_⟩
  have hw := (hJ i).mp (hj hi)
  have hwi := (hJ (c i)).mp (hj (apply_mem_support.mpr hi))
  have he : B (c i) = A i := B.eq_symm_apply.mp (hval i hi)
  rw [he] at hwi ⊢
  have hdiff : A (c i) ≠ A i := A.injective.ne (mem_support.mp hi)
  have hu : p.womanRank (A i) i < p.womanRank (A i) (c i) :=
    lt_of_le_of_ne (le_of_not_gt fun h ↦ hA _ _ ⟨hdiff, hwi,
      by simpa only [Equiv.symm_apply_apply] using h⟩)
      ((p.womanRank _).injective.ne (mem_support.mp hi).symm)
  apply (firstEligible_iff_no_interception p hA i hw (hval i hi ▸ hu)).mpr
  rintro ⟨j, hr⟩
  have hr' : RankInterception p A B i j := hr
  exact hn i (mem_biUnion.mpr ⟨c, hc, hi⟩) j (hr'.mem_image hB hJ)
    hr'.off_spouses.1 hr'.off_spouses.2 hr'

/-- The families are disjoint, even if an interception occurs. -/
theorem forcedShortCycles_disjoint_background (p : Profile n) (A B : Matching n)
    (J : Finset (Fin n)) (L : ℕ) :
    Disjoint (forcedShortCycles A B J L) (backgroundShortCycles p A B L) := by
  classical
  refine disjoint_left.mpr fun c hc hb ↦ ?_
  have hf := (mem_filter.mp hc).1
  have hcyc := (mem_cycleFactorsFinset_iff.mp hf).1
  obtain ⟨i, hi⟩ := card_pos.mp ((by decide : 0 < 2).trans_le hcyc.two_le_card_support)
  exact disjoint_left.mp (mem_filter.mp hb).2 hi (mem_cycleFactorsFinset_support_le hf hi)

/-- On no interception the actual cap counts all forced and all background cycles. -/
theorem forced_add_background_le_of_no_interception (p : Profile n) (A B : Matching n)
    (J : Finset (Fin n)) (L : ℕ) (hA : IsStable p A) (hB : IsStable p B)
    (hJ : ∀ i, i ∈ J ↔ p.manRank i (B i) < p.manRank i (A i))
    (hn : ∀ i ∈ forcedWorkers A B J L, ∀ j ∈ J.image A, A i ≠ j → B i ≠ j →
      ¬ RankInterception p A B i j) :
    (forcedShortCycles A B J L).card + (backgroundShortCycles p A B L).card ≤
      (shortCycles p B L).card := by
  classical
  rw [← card_union_of_disjoint (forcedShortCycles_disjoint_background p A B J L)]
  exact card_le_card (union_subset
    (forcedShortCycles_subset_of_no_interception p A B J L hA hB hJ hn) (filter_subset _ _))

/-- Either matching carries an invariant worker orientation to the same unit set. -/
theorem image_eq_image_of_orientation (A B : Matching n) (J : Finset (Fin n))
    (hJ : ∀ i, B.symm (A i) ∈ J ↔ i ∈ J) : J.image A = J.image B := by
  ext j
  have hmem (e : Matching n) : j ∈ J.image e ↔ e.symm j ∈ J := by
    constructor
    · rintro hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      simpa using hi
    · exact fun hj ↦ mem_image.mpr ⟨e.symm j, hj, e.apply_symm_apply j⟩
  simpa only [hmem, Equiv.apply_symm_apply] using (hJ (A.symm j)).symm

/-- Common workers are exactly those outside the relative permutation's support. -/
theorem disjoint_relative_support_iff (A B : Matching n) (S C : Finset (Fin n))
    (hC : ∀ i, i ∈ C ↔ A i = B i) :
    _root_.Disjoint S (support (A.trans B.symm)) ↔ S ⊆ C := by
  rw [disjoint_left]
  constructor
  · intro h i hi
    exact (hC i).mpr (B.symm_apply_eq.mp (notMem_support.mp (h hi)))
  · intro h i hi
    exact notMem_support.mpr (B.symm_apply_eq.mpr ((hC i).mp (h hi)))

/-- Alternative form used to apply the common-worker count bound directly. -/
theorem backgroundShortCycles_eq_filter_common (p : Profile n) (A B : Matching n)
    (L : ℕ) (C : Finset (Fin n)) (hC : ∀ i, i ∈ C ↔ A i = B i) :
    backgroundShortCycles p A B L = (shortCycles p B L).filter fun c ↦ c.support ⊆ C := by
  classical
  ext c
  simp only [backgroundShortCycles, mem_filter, disjoint_relative_support_iff A B _ C hC]

/-- The background count agrees with the common-worker graph statistic once
the non-diagonal arcs out of common workers give the actual first eligible unit. -/
theorem backgroundShortCycles_card_eq_commonForwardCycleCount
    (p : Profile n) (A B : Matching n) (L : ℕ) (C : Finset (Fin n))
    (hC : ∀ i, i ∈ C ↔ A i = B i) (f : Fin n → Option (Fin n))
    (harc : ∀ i ∈ C, ∀ j, i ≠ j → (f i = some j ↔ FirstEligible p B i (B j))) :
    (backgroundShortCycles p A B L).card = commonForwardCycleCount C L f := by
  classical
  apply congrArg Finset.card
  ext c
  simp only [backgroundShortCycles, shortCycles, mem_filter, mem_univ, true_and,
    disjoint_relative_support_iff A B _ C hC,
    mem_commonForwardCycles, mem_Icc, RealizesDirectedCycle]
  constructor
  · rintro ⟨⟨hc, hlo, hhi, h⟩, hs⟩
    exact ⟨⟨hc, hs, hlo, hhi⟩, hc, fun i hi ↦
      (harc i (hs hi) _ (mem_support.mp hi).symm).mpr (h i hi)⟩
  · rintro ⟨⟨hc, hs, hlo, hhi⟩, -, h⟩
    exact ⟨⟨hc, hlo, hhi, fun i hi ↦
      (harc i (hs hi) _ (mem_support.mp hi).symm).mp (h i hi)⟩, hs⟩

/-- Restricting to an invariant finite set and extending by the identity keeps
exactly the ambient factors whose support lies inside that set. -/
theorem cycleFactorsFinset_extend_restrict (r : Matching n) (J : Finset (Fin n))
    (hJ : ∀ i, r i ∈ J ↔ i ∈ J) :
    (r.subtypePerm hJ).ofSubtype.cycleFactorsFinset =
      r.cycleFactorsFinset.filter fun c ↦ c.support ⊆ J := by
  classical
  let g := (r.subtypePerm hJ).ofSubtype
  have hsub : g.support ⊆ J := by
    intro i hi
    by_contra hn
    exact mem_support.mp hi (ofSubtype_apply_of_not_mem _ hn)
  have hagree (i : Fin n) (hi : i ∈ J) : g i = r i := ofSubtype_apply_of_mem _ hi
  ext c
  rw [mem_filter]
  constructor
  · intro hc
    have hcu := (mem_cycleFactorsFinset_support_le hc).trans hsub
    obtain ⟨hcyc, hcg⟩ := mem_cycleFactorsFinset_iff.mp hc
    exact ⟨mem_cycleFactorsFinset_iff.mpr ⟨hcyc, fun i hi ↦
      (hcg i hi).trans (hagree i (hcu hi))⟩, hcu⟩
  · rintro ⟨hc, hcu⟩
    obtain ⟨hcyc, hcf⟩ := mem_cycleFactorsFinset_iff.mp hc
    exact mem_cycleFactorsFinset_iff.mpr ⟨hcyc, fun i hi ↦
      (hcf i hi).trans (hagree i (hcu hi)).symm⟩

/-- The multiset of forced lengths is the restricted permutation's short cycle type. -/
theorem forcedShortCycles_lengths (A B : Matching n) (J : Finset (Fin n)) (L : ℕ)
    (hJ : ∀ i, B.symm (A i) ∈ J ↔ i ∈ J) :
    (forcedShortCycles A B J L).val.map (Finset.card ∘ support) =
      ((subtypePerm (A.trans B.symm) hJ).cycleType.filter (· ≤ L)) := by
  classical
  let r : Matching n := A.trans B.symm
  let s : Equiv.Perm J := r.subtypePerm hJ
  have htype : s.ofSubtype.cycleType = s.cycleType := cycleType_ofSubtype (g := s)
  change _ = s.cycleType.filter _
  rw [← htype, Equiv.Perm.cycleType, Multiset.filter_map]
  change _ = (s.ofSubtype.cycleFactorsFinset.filter (fun c ↦ c.support.card ≤ L)).val.map _
  rw [show s.ofSubtype.cycleFactorsFinset = _ from cycleFactorsFinset_extend_restrict r J hJ,
    filter_filter]
  rfl

/-- The count of forced cycles is the number of short entries of the restricted cycle type. -/
theorem forcedShortCycles_card (A B : Matching n) (J : Finset (Fin n)) (L : ℕ)
    (hJ : ∀ i, B.symm (A i) ∈ J ↔ i ∈ J) :
    (forcedShortCycles A B J L).card =
      ((subtypePerm (A.trans B.symm) hJ).cycleType.filter (· ≤ L)).card := by
  rw [← forcedShortCycles_lengths A B J L hJ, Multiset.card_map]
  rfl

/-- The number of workers in the selected cycles counts their lengths without overlap. -/
theorem forcedWorkers_card (A B : Matching n) (J : Finset (Fin n)) (L : ℕ)
    (hJ : ∀ i, B.symm (A i) ∈ J ↔ i ∈ J) :
    (forcedWorkers A B J L).card =
      ((subtypePerm (A.trans B.symm) hJ).cycleType.filter (· ≤ L)).sum := by
  rw [← forcedShortCycles_lengths A B J L hJ, forcedWorkers, Finset.card_biUnion]
  · rfl
  · intro c hc d hd hcd
    exact disjoint_iff_disjoint_support.mp (cycleFactorsFinset_pairwise_disjoint _
      (mem_filter.mp hc).1 (mem_filter.mp hd).1 hcd)

end StableMatchingRefutation
