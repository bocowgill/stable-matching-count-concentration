module

public import StableMatchingRefutation.Marking

/-! # Short cycles of an independent successor map

Score and cycle arguments adapted from the private LennonPittel development at 74c5030b. -/

@[expose] public section
open Function Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped Topology BigOperators ENNReal
namespace StableMatchingRefutation
def RealizesDirectedCycle {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Option ι) (σ : Equiv.Perm ι) : Prop := σ.IsCycle ∧ ∀ i ∈ σ.support, f i = some (σ i)
/-- The same outgoing arc at a shared vertex forces two realized cycles to coincide. -/
theorem RealizesDirectedCycle.eq_of_mem_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → Option ι} {σ τ : Equiv.Perm ι} (hσ : RealizesDirectedCycle f σ)
    (hτ : RealizesDirectedCycle f τ) {i : ι} (hiσ : i ∈ σ.support)
    (hiτ : i ∈ τ.support) : σ = τ := by
  have hagree (j : ι) (hjσ : j ∈ σ.support) (hjτ : j ∈ τ.support) : σ j = τ j :=
    Option.some.inj ((hσ.2 j hjσ).symm.trans (hτ.2 j hjτ))
  have horbit (k : ℕ) : (σ ^ k) i = (τ ^ k) i ∧
      (σ ^ k) i ∈ σ.support ∧ (τ ^ k) i ∈ τ.support := by
    induction k with
    | zero => simpa using And.intro (rfl : i = i) (And.intro hiσ hiτ)
    | succ k ih =>
      obtain ⟨heq, hs, ht⟩ := ih
      simp only [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨(hagree _ hs (heq ▸ ht)).trans (congrArg τ heq),
        Equiv.Perm.apply_mem_support.mpr hs, Equiv.Perm.apply_mem_support.mpr ht⟩
  apply Equiv.ext
  intro j
  by_cases hj : j ∈ σ.support
  · obtain ⟨k, hk⟩ := hσ.1.exists_pow_eq
      (Equiv.Perm.mem_support.mp hiσ) (Equiv.Perm.mem_support.mp hj)
    apply hagree j hj
    rw [← hk, (horbit k).1]
    exact (horbit k).2.2
  · have hjτ : j ∉ τ.support := by
      intro hjτ
      obtain ⟨k, hk⟩ := hτ.1.exists_pow_eq
        (Equiv.Perm.mem_support.mp hiτ) (Equiv.Perm.mem_support.mp hjτ)
      apply hj
      rw [← hk, ← (horbit k).1]
      exact (horbit k).2.1
    exact (Equiv.Perm.notMem_support.mp hj).trans (Equiv.Perm.notMem_support.mp hjτ).symm

/-- Distinct realized cycles have disjoint supports. -/
theorem RealizesDirectedCycle.disjoint_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → Option ι} {σ τ : Equiv.Perm ι} (hσ : RealizesDirectedCycle f σ)
    (hτ : RealizesDirectedCycle f τ) (hne : σ ≠ τ) : Disjoint σ.support τ.support :=
  Finset.disjoint_left.mpr fun _ hiσ hiτ ↦ hne (hσ.eq_of_mem_support hτ hiσ hiτ)
section CyclicOrders
open Equiv.Perm Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem cycleType_ofSubtype_eq_iff {S : Finset ι} (τ : Equiv.Perm S) :
    τ.cycleType = {S.card} ↔ (ofSubtype τ).IsCycle ∧ (ofSubtype τ).support = S := by
  have htype : (ofSubtype τ).cycleType = τ.cycleType :=
    cycleType_extendDomain (α := ↥S) (p := fun i ↦ i ∈ S) (Equiv.refl _) (g := τ)
  rw [← htype]
  constructor
  · intro h
    have hc : (ofSubtype τ).IsCycle := card_cycleType_eq_one.mp (by rw [h]; rfl)
    have hs : (ofSubtype τ).support.card = S.card := by
      rw [← sum_cycleType, h, Multiset.sum_singleton]
    refine ⟨hc, eq_of_subset_of_card_le ?_ hs.ge⟩
    intro i hi
    by_contra hn
    exact (mem_support.mp hi) (ofSubtype_apply_of_not_mem τ hn)
  · rintro ⟨hc, hs⟩
    rw [hc.cycleType, hs]

open Classical in
/-- A prescribed support of size at least two admits exactly the cyclic orders of that support. -/
theorem card_cyclesWithSupport (S : Finset ι) (hS : 2 ≤ S.card) :
    (Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ.IsCycle ∧ σ.support = S)).card =
      (S.card - 1).factorial := by
  let A := Finset.univ.filter (fun τ : Equiv.Perm S ↦ τ.cycleType = {S.card})
  have hcount : A.card = (S.card - 1).factorial := by
    have hcard : Fintype.card S = S.card := Fintype.card_coe S
    simpa only [A, hcard, Nat.choose_self, mul_one] using
      (card_of_cycleType_singleton (α := S) hS hcard.ge)
  rw [← hcount]
  symm
  refine Finset.card_bij (fun τ _ ↦ ofSubtype τ) ?_ ?_ ?_
  · intro τ hτ
    exact mem_filter.mpr ⟨mem_univ _, (cycleType_ofSubtype_eq_iff τ).mp (mem_filter.mp hτ).2⟩
  · intro τ₁ _ τ₂ _ h
    exact ofSubtype_injective h
  · intro σ hσ
    obtain ⟨hc, hs⟩ := (mem_filter.mp hσ).2
    have hInv := isInvariant_of_support_le (show σ.support ⊆ S from hs.le)
    let τ := σ.subtypePerm hInv
    have heq : ofSubtype τ = σ :=
      (ofSubtype_eq_iff hInv).mpr ⟨hs.le, fun _ ↦ rfl⟩
    refine ⟨τ, mem_filter.mpr ⟨mem_univ _, (cycleType_ofSubtype_eq_iff τ).mpr ?_⟩, heq⟩
    rw [heq]
    exact ⟨hc, hs⟩
end CyclicOrders

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The candidate cycles with support contained in the common labels and length in `K`. -/
noncomputable def commonForwardCycles (C : Finset ι) (K : Finset ℕ) :
    Finset (Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter fun σ ↦ σ.IsCycle ∧ σ.support ⊆ C ∧ σ.support.card ∈ K

theorem mem_commonForwardCycles {C : Finset ι} {K : Finset ℕ} {σ : Equiv.Perm ι} :
    σ ∈ commonForwardCycles C K ↔ σ.IsCycle ∧ σ.support ⊆ C ∧ σ.support.card ∈ K := by
  classical
  simp [commonForwardCycles]

/-- Count the realized cycles among the candidates in a fixed finite set. -/
noncomputable def realizedForwardCycleCount (S : Finset (Equiv.Perm ι)) (f : ι → Option ι) :
    ℕ := by
  classical
  exact (S.filter (RealizesDirectedCycle f)).card

/-- The number of realized cycles of lengths two through `L` using only common labels. -/
noncomputable def commonForwardCycleCount (C : Finset ι) (L : ℕ) (f : ι → Option ι) :
    ℕ :=
  realizedForwardCycleCount (commonForwardCycles C (Finset.Icc 2 L)) f

/-- The event that a prescribed cycle is realized by the outcome rows. -/
def forwardCycleEvent (σ : Equiv.Perm ι) : Set (ι → Option ι) :=
  {f | RealizesDirectedCycle f σ}

section RowLaws

variable [MeasurableSpace (Option ι)]

private theorem measureReal_pi_prescribed (ν : ι → Measure (Option ι))
    [∀ i, IsProbabilityMeasure (ν i)] (s : Finset ι) (a : ι → Option ι) :
    (Measure.pi ν).real {f | ∀ i ∈ s, f i = a i} = ∏ i ∈ s, (ν i).real {a i} := by
  let B (i : ι) : Set (Option ι) := if i ∈ s then {a i} else univ
  have hB : {f | ∀ i ∈ s, f i = a i} = univ.pi B := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ s <;> simp [B, hi, h]
    · intro h i hi
      simpa [B, hi] using h i
  rw [hB, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hp (i : ι) : ((ν i) (B i)).toReal = if i ∈ s then (ν i).real {a i} else 1 := by
    by_cases hi : i ∈ s <;> simp [B, hi, measureReal_def]
  simp_rw [hp]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- The probability of realizing a prescribed cycle is the product of its arc probabilities. -/
theorem measureReal_forwardCycleEvent (ν : ι → Measure (Option ι))
    [∀ i, IsProbabilityMeasure (ν i)] {σ : Equiv.Perm ι} (hσ : σ.IsCycle) :
    (Measure.pi ν).real (forwardCycleEvent σ) = ∏ i ∈ σ.support, (ν i).real {some (σ i)} := by
  simp only [forwardCycleEvent, RealizesDirectedCycle, hσ, true_and]
  exact measureReal_pi_prescribed ν _ _

/-- For distinct cycles, joint probability is no greater than the product of their probabilities. -/
theorem measureReal_inter_forwardCycleEvent_le (ν : ι → Measure (Option ι))
    [∀ i, IsProbabilityMeasure (ν i)] {σ τ : Equiv.Perm ι} (hσ : σ.IsCycle)
    (hτ : τ.IsCycle) (hne : σ ≠ τ) :
    (Measure.pi ν).real (forwardCycleEvent σ ∩ forwardCycleEvent τ) ≤
      (Measure.pi ν).real (forwardCycleEvent σ) * (Measure.pi ν).real (forwardCycleEvent τ) := by
  classical
  by_cases hd : Disjoint σ.support τ.support
  · let a (i : ι) := if i ∈ σ.support then some (σ i) else some (τ i)
    have he : forwardCycleEvent σ ∩ forwardCycleEvent τ =
        {f | ∀ i ∈ σ.support ∪ τ.support, f i = a i} := by
      ext f
      simp only [Set.mem_inter_iff, forwardCycleEvent, Set.mem_ofPred_eq, RealizesDirectedCycle,
        hσ, hτ, true_and]
      constructor
      · rintro ⟨hs, ht⟩ i hi
        by_cases hs' : i ∈ σ.support
        · simpa only [a, ite_eq_left hs'] using hs i hs'
        · simpa only [a, ite_eq_right hs'] using ht i ((Finset.mem_union.mp hi).resolve_left hs')
      · intro h
        exact ⟨fun i hi ↦ by simpa only [a, ite_eq_left hi] using h i (Finset.mem_union_left _ hi),
          fun i hi ↦ by
            have hnot := fun hmem ↦ Finset.disjoint_left.mp hd hmem hi
            simpa only [a, ite_eq_right hnot] using h i (Finset.mem_union_right _ hi)⟩
    rw [he, measureReal_pi_prescribed, Finset.prod_union hd,
      measureReal_forwardCycleEvent ν hσ, measureReal_forwardCycleEvent ν hτ]
    refine le_of_eq (congrArg₂ (· * ·) ?_ ?_)
    · exact Finset.prod_congr rfl fun i hi ↦ by simp only [a, ite_eq_left hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [a, ite_eq_right (show i ∉ σ.support from fun h ↦ Finset.disjoint_left.mp hd h hi)]
  · have he : forwardCycleEvent σ ∩ forwardCycleEvent τ = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ hd ?_
      exact hf.1.disjoint_support hf.2 hne
    rw [he, measureReal_empty]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg

private noncomputable def cycleIndicator (σ : Equiv.Perm ι) (f : ι → Option ι) : ℝ :=
  (forwardCycleEvent σ).indicator (1 : (ι → Option ι) → ℝ) f

omit [MeasurableSpace (Option ι)] in
private theorem count_eq_sum_cycleIndicator (S : Finset (Equiv.Perm ι)) :
    (fun f ↦ (realizedForwardCycleCount S f : ℝ)) =
      fun f ↦ ∑ σ ∈ S, cycleIndicator σ f := by
  classical
  funext f
  simp only [realizedForwardCycleCount, cycleIndicator, Set.indicator_apply, forwardCycleEvent,
    Set.mem_ofPred_eq, Pi.one_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

variable [MeasurableSingletonClass (Option ι)]

private theorem cycleIndicator_memLp (ν : Measure (ι → Option ι)) [IsFiniteMeasure ν]
    (σ : Equiv.Perm ι) : MemLp (cycleIndicator σ) 2 ν :=
  memLp_indicator_const 2
    (MeasurableSet.of_discrete : MeasurableSet (forwardCycleEvent σ)).nullMeasurableSet
    (1 : ℝ) (Or.inr (measure_ne_top _ _))

theorem realizedForwardCycleCount_memLp (ν : Measure (ι → Option ι)) [IsFiniteMeasure ν]
    (S : Finset (Equiv.Perm ι)) :
    MemLp (fun f ↦ (realizedForwardCycleCount S f : ℝ)) 2 ν := by
  rw [count_eq_sum_cycleIndicator]
  simpa only [← Finset.sum_apply] using memLp_finsetSum' S fun σ _ ↦ cycleIndicator_memLp ν σ

/-- The expected cycle count is the sum of the individual cycle probabilities. -/
theorem integral_realizedForwardCycleCount (ν : Measure (ι → Option ι)) [IsFiniteMeasure ν]
    (S : Finset (Equiv.Perm ι)) :
    (∫ f, (realizedForwardCycleCount S f : ℝ) ∂ν) =
      ∑ σ ∈ S, ν.real (forwardCycleEvent σ) := by
  rw [count_eq_sum_cycleIndicator]
  rw [integral_finsetSum _ fun σ _ ↦ (cycleIndicator_memLp ν σ).integrable (by simp)]
  exact Finset.sum_congr rfl fun σ _ ↦ integral_indicator_one MeasurableSet.of_discrete

omit [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)] in
private theorem cycleIndicator_mul_eq_indicator (σ τ : Equiv.Perm ι) :
    cycleIndicator σ * cycleIndicator τ =
      (forwardCycleEvent σ ∩ forwardCycleEvent τ).indicator (1 : (ι → Option ι) → ℝ) := by
  classical
  funext f
  by_cases hσ : f ∈ forwardCycleEvent σ <;> by_cases hτ : f ∈ forwardCycleEvent τ <;>
    simp [cycleIndicator, hσ, hτ]

/-- Disjoint row sets give independent cycle tests. Distinct intersecting
cycles are mutually exclusive. These facts bound the variance by the mean. -/
theorem variance_realizedForwardCycleCount_le (ν : ι → Measure (Option ι))
    [∀ i, IsProbabilityMeasure (ν i)] (S : Finset (Equiv.Perm ι))
    (hS : ∀ σ ∈ S, σ.IsCycle) :
    Var[fun f ↦ (realizedForwardCycleCount S f : ℝ); Measure.pi ν] ≤
      ∫ f, (realizedForwardCycleCount S f : ℝ) ∂(Measure.pi ν) := by
  classical
  rw [integral_realizedForwardCycleCount, count_eq_sum_cycleIndicator,
    variance_fun_sum' (fun σ _ ↦ cycleIndicator_memLp (Measure.pi ν) σ)]
  apply Finset.sum_le_sum
  intro σ hσ
  calc
    _ ≤ ∑ τ ∈ S, if τ = σ then (Measure.pi ν).real (forwardCycleEvent σ) else 0 := by
      refine Finset.sum_le_sum fun τ hτ ↦ ?_
      rw [covariance_eq_sub (cycleIndicator_memLp (Measure.pi ν) σ)
        (cycleIndicator_memLp (Measure.pi ν) τ), cycleIndicator_mul_eq_indicator,
        integral_indicator_one MeasurableSet.of_discrete]
      simp only [cycleIndicator, integral_indicator_one MeasurableSet.of_discrete]
      by_cases he : τ = σ
      · subst τ
        simp only [Set.inter_self]
        exact sub_le_self _ (mul_nonneg measureReal_nonneg measureReal_nonneg)
      · rw [ite_eq_right he]
        exact sub_nonpos.mpr (measureReal_inter_forwardCycleEvent_le ν (hS σ hσ) (hS τ hτ)
          (Ne.symm he))
    _ = _ := by simp [hσ]

end RowLaws

section ReferenceWeights

/-- The independent samples of `k` distinct labels all lying in `C`. -/
private noncomputable def injectiveCommonLabels (C : Finset ι) (k : ℕ) :
    Finset (Fin k → ι) := by
  classical
  exact Finset.univ.filter fun x ↦ Function.Injective x ∧ ∀ i, x i ∈ C

private theorem mem_injectiveCommonLabels {C : Finset ι} {k : ℕ} {x : Fin k → ι} :
    x ∈ injectiveCommonLabels C k ↔ Function.Injective x ∧ ∀ i, x i ∈ C := by
  classical
  simp [injectiveCommonLabels]

/-- The weight of the injective samples is the elementary symmetric sum
over common labels times the number of orderings of a support. -/
private theorem sum_injectiveCommonLabels_eq (C : Finset ι) (k : ℕ) (r : ι → ℝ≥0∞) :
    (∑ x ∈ injectiveCommonLabels C k, ∏ i, r (x i)) =
      (k.factorial : ℝ≥0∞) * ∑ s ∈ C.powersetCard k, ∏ i ∈ s, r i := by
  classical
  let G := injectiveCommonLabels C k
  let supp (x : Fin k → ι) := Finset.univ.image x
  have hm (x : Fin k → ι) (hx : x ∈ G) : supp x ∈ C.powersetCard k := by
    obtain ⟨hinj, hC⟩ := mem_injectiveCommonLabels.mp hx
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · rintro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      exact hC j
    · rw [show supp x = Finset.univ.image x from rfl,
        Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard (s : Finset ι) (hs : s ∈ C.powersetCard k) :
      (G.filter (fun x ↦ supp x = s)).card = k.factorial := by
    obtain ⟨hsC, hsk⟩ := Finset.mem_powersetCard.mp hs
    let E := G.filter (fun x ↦ supp x = s)
    let f (x : E) : Fin k ≃ s := by
      have hx := Finset.mem_filter.mp x.property
      have hxi := (mem_injectiveCommonLabels.mp hx.1).1
      let g (j : Fin k) : s := ⟨x.val j, hx.2 ▸ Finset.mem_image_of_mem x.val (Finset.mem_univ j)⟩
      exact Equiv.ofBijective g ⟨fun _ _ h ↦ hxi (congrArg Subtype.val h), fun i ↦ by
        have hi : i.val ∈ supp x.val := hx.2.symm ▸ i.property
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
        exact ⟨j, Subtype.ext hj⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro x y h
        exact Subtype.ext (funext fun i ↦ congrArg (fun e : Fin k ≃ s ↦ (e i).val) h)
      · intro e
        let g (i : Fin k) := (e i).val
        have hg : g ∈ G := mem_injectiveCommonLabels.mpr
          ⟨Subtype.val_injective.comp e.injective, fun i ↦ hsC (e i).property⟩
        have hgs : supp g = s := by
          ext i
          constructor
          · intro hi
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
            exact (e j).property
          · intro hi
            obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩
        refine ⟨⟨g, Finset.mem_filter.mpr ⟨hg, hgs⟩⟩, ?_⟩
        exact Equiv.ext fun i ↦ Subtype.ext rfl
    let t : Fin k ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin, hsk])
    have h := Fintype.card_congr (Equiv.ofBijective f hf)
    rw [Fintype.card_coe, ← Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) t),
      Fintype.card_perm, Fintype.card_fin] at h
    exact h
  calc
    _ = ∑ x ∈ G, ∏ i ∈ supp x, r i := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact (Finset.prod_image (mem_injectiveCommonLabels.mp hx).1.injOn).symm
    _ = ∑ s ∈ C.powersetCard k, ∑ x ∈ G.filter (fun x ↦ supp x = s), ∏ i ∈ s, r i :=
      (Finset.sum_fiberwise_of_maps_to' hm (fun s ↦ ∏ i ∈ s, r i)).symm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Finset.sum_const, nsmul_eq_mul, hcard s hs]

/-- A length-`k` cycle has `(k - 1)!` cyclic orders of its support. -/
private theorem sum_commonForwardCycles_singleton (C : Finset ι) {k : ℕ} (hk : 2 ≤ k)
    (p : ι → ℝ) :
    (∑ σ ∈ commonForwardCycles C {k}, ∏ i ∈ σ.support, p i) =
      ((k - 1).factorial : ℝ) * ∑ s ∈ C.powersetCard k, ∏ i ∈ s, p i := by
  classical
  let S := commonForwardCycles C {k}
  have hm (σ : Equiv.Perm ι) (hσ : σ ∈ S) : σ.support ∈ C.powersetCard k := by
    obtain ⟨-, hsub, hlen⟩ := mem_commonForwardCycles.mp hσ
    exact Finset.mem_powersetCard.mpr ⟨hsub, Finset.mem_singleton.mp hlen⟩
  rw [← Finset.sum_fiberwise_of_maps_to' hm (fun s ↦ ∏ i ∈ s, p i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hsub, hlen⟩ := Finset.mem_powersetCard.mp hs
  have hfiber : S.filter (fun σ ↦ σ.support = s) =
      Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ.IsCycle ∧ σ.support = s) := by
    ext σ
    simp only [Finset.mem_filter, mem_commonForwardCycles, Finset.mem_singleton,
      Finset.mem_univ, true_and, S]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦
      ⟨⟨h.1, h.2.symm ▸ hsub, (congrArg Finset.card h.2).trans hlen⟩, h.2⟩⟩
  rw [hfiber, Finset.sum_const, nsmul_eq_mul, card_cyclesWithSupport s (hlen.symm ▸ hk), hlen]
/-- The total reference weight of k-cycles is at most 1/k. -/
theorem cycleReference_upper (C : Finset ι) {k : ℕ} (hk : 2 ≤ k) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) : (∑ σ ∈ commonForwardCycles C {k}, ∏ i ∈ σ.support, p i) ≤ 1 / (k : ℝ) := by
  classical
  let r (i : ι) := ENNReal.ofReal (p i)
  let E : ℝ := ∑ s ∈ C.powersetCard k, ∏ i ∈ s, p i
  let B := ∑ x ∈ injectiveCommonLabels C k, ∏ i, r (x i)
  have hr : ∑ i, r i = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i), hp₁, ENNReal.ofReal_one]
  have hB : B = ENNReal.ofReal ((k.factorial : ℝ) * E) := by
    rw [show B = _ from sum_injectiveCommonLabels_eq C k r, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
    congr 1
    unfold E
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hp i)]
    exact Finset.sum_congr rfl fun s _ ↦
      (ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hp i)).symm
  have hup : B ≤ 1 := by
    calc
      B ≤ ∑ x : Fin k → ι, ∏ i, r (x i) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 1 := by rw [← Fintype.prod_sum]; simp [hr]
  have hE0 : 0 ≤ (k.factorial : ℝ) * E :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      Finset.prod_nonneg fun i _ ↦ hp i)
  have hup' : (k.factorial : ℝ) * E ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    simpa only [← hB, ENNReal.ofReal_one] using hup
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hf : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (show k ≠ 0 by omega)
  rw [sum_commonForwardCycles_singleton C hk p]
  apply (le_div_iff₀ hk0).mpr
  calc
      _ = (k.factorial : ℝ) * E := by rw [← hf]; ring
      _ ≤ _ := hup'
end ReferenceWeights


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

variable [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
theorem integral_commonForwardCycleCount_eq_sum_lengths (ν : Measure (ι → Option ι))
    [IsFiniteMeasure ν] (C : Finset ι) (L : ℕ) :
    (∫ f, (commonForwardCycleCount C L f : ℝ) ∂ν) =
      ∑ k ∈ Finset.Icc 2 L,
        ∫ f, (realizedForwardCycleCount (commonForwardCycles C {k}) f : ℝ) ∂ν := by
  classical
  unfold commonForwardCycleCount
  simp only [integral_realizedForwardCycleCount]
  let S := commonForwardCycles C (Finset.Icc 2 L)
  have hm (σ : Equiv.Perm ι) (hσ : σ ∈ S) : σ.support.card ∈ Finset.Icc 2 L :=
    (mem_commonForwardCycles.mp hσ).2.2
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun σ ↦ ν.real (forwardCycleEvent σ))]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext σ
  simp only [Finset.mem_filter, mem_commonForwardCycles, Finset.mem_singleton, S]
  constructor
  · rintro ⟨⟨hσ, hC, -⟩, hlen⟩
    exact ⟨hσ, hC, hlen⟩
  · rintro ⟨hσ, hC, rfl⟩
    exact ⟨⟨hσ, hC, hk⟩, rfl⟩
end StableMatchingRefutation
