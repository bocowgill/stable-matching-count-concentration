module

public import Mathlib
public import FormalConjecturesForMathlib.Combinatorics.StableMarriage

/-! # The short-cycle cap and the single-cell interception estimate -/

@[expose] public section

open MeasureTheory Set StableMarriage

namespace StableMatchingRefutation

/-- The first eligible unit below worker i's current partner, specified without a tie breaker
because a preference row is a permutation. -/
def FirstEligible {n : ℕ} (p : Profile n) (B : Matching n) (i j : Fin n) : Prop :=
  p.manRank i (B i) < p.manRank i j ∧ p.womanRank j i < p.womanRank j (B.symm j) ∧
  ∀ k, p.manRank i (B i) < p.manRank i k → p.manRank i k < p.manRank i j →
    ¬ p.womanRank k i < p.womanRank k (B.symm k)

/-- An exposed short cycle is counted once, as a permutation fixing every vertex outside
the cycle. Its arrows point to workers, so the target unit of arrow i → c(i) is B(c(i)). -/
noncomputable def shortCycles {n : ℕ} (p : Profile n) (B : Matching n) (L : ℕ) :
    Finset (Matching n) := by
  classical
  exact Finset.univ.filter fun c ↦ c.IsCycle ∧ 2 ≤ c.support.card ∧ c.support.card ≤ L ∧
    ∀ i ∈ c.support, FirstEligible p B i (B (c i))

/-- An earlier eligible cell must be between the two worker ranks AND the two unit ranks.
Only stability at A and strict preference orders are needed. -/
theorem interception_rectangle {n : ℕ} (p : Profile n) {A B : Matching n}
    (hs : IsStable p A) {i j : Fin n} (hoff : A i ≠ j) :
    (p.manRank i (B i) < p.manRank i j ∧ p.manRank i j < p.manRank i (A i) ∧
      p.womanRank j i < p.womanRank j (B.symm j)) ↔
    (p.manRank i (B i) < p.manRank i j ∧ p.manRank i j < p.manRank i (A i) ∧
      p.womanRank j (A.symm j) < p.womanRank j i ∧ p.womanRank j i < p.womanRank j (B.symm j)) := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hnot : ¬ p.womanRank j i < p.womanRank j (A.symm j) :=
      fun h ↦ hs i j ⟨hoff, h₂, h⟩
    have hne : p.womanRank j (A.symm j) ≠ p.womanRank j i := by
      intro he
      exact hoff (by rw [← (p.womanRank j).injective he, A.apply_symm_apply])
    exact ⟨h₁, h₂, lt_of_le_of_ne (le_of_not_gt hnot) hne, h₃⟩
  · rintro ⟨h₁, h₂, -, h₃⟩
    exact ⟨h₁, h₂, h₃⟩

/-- Thus a target A(i) is the actual successor iff there is no intervening rectangle. -/
theorem firstEligible_iff_no_interception {n : ℕ} (p : Profile n) {A B : Matching n}
    (hs : IsStable p A) (i : Fin n)
    (hw : p.manRank i (B i) < p.manRank i (A i))
    (hu : p.womanRank (A i) i < p.womanRank (A i) (B.symm (A i))) :
    FirstEligible p B i (A i) ↔ ¬ ∃ j, p.manRank i (B i) < p.manRank i j ∧
      p.manRank i j < p.manRank i (A i) ∧ p.womanRank j (A.symm j) < p.womanRank j i ∧
      p.womanRank j i < p.womanRank j (B.symm j) := by
  constructor
  · rintro ⟨-, -, hn⟩ ⟨j, h₁, h₂, -, h₃⟩
    exact hn j h₁ h₂ h₃
  · intro hn
    refine ⟨hw, hu, fun j h₁ h₂ h₃ ↦ ?_⟩
    have hoff : A i ≠ j := fun he ↦ (ne_of_lt h₂) (congrArg (p.manRank i) he.symm)
    exact hn ⟨j, (interception_rectangle p hs hoff).mp ⟨h₁, h₂, h₃⟩⟩

/-- Continuous cell model: remove the two blocking rectangles from the unit square.
Boundaries have area zero; using closed rectangles makes inclusions literal. -/
def allowedCell (xA yA xB yB : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 1 ×ˢ Icc 0 1) \ ((Icc 0 xA ×ˢ Icc 0 yA) ∪ (Icc 0 xB ×ˢ Icc 0 yB))

/-- Once the spouse scores are fixed, the admissible off-spouse arrays are a product
of allowed cell regions. Conditioning on the *whole* product yields the normalized
area of a single cell, not an additional bias from the other cells. -/
theorem conditional_cell_marginal {ι : Type*} [Fintype ι]
    (R : ι → Set (ℝ × ℝ)) (hm : ∀ i, MeasurableSet (R i))
    (hp : ∀ i, 0 < volume.real (R i)) (i : ι) (E : Set (ℝ × ℝ)) :
    (ProbabilityTheory.cond (Measure.pi (fun _ : ι ↦ (volume : Measure (ℝ × ℝ))))
      (univ.pi R)).real {x | x i ∈ E} =
      volume.real (E ∩ R i) / volume.real (R i) := by
  classical
  let R' (j : ι) := if j = i then (E ∩ R j) else R j
  have hset : univ.pi R ∩ {x | x i ∈ E} = univ.pi R' := by
    ext x
    simp only [mem_inter_iff, mem_univ_pi, mem_ofPred_eq]
    constructor
    · rintro ⟨h,e⟩ j
      by_cases hj : j = i
      · subst j
        exact (by simpa [R'] using (show x i ∈ E ∩ R i from ⟨e,h i⟩))
      · simpa [R', hj] using h j
    · intro h
      have hi : x i ∈ E ∩ R i := by simpa [R'] using h i
      refine ⟨fun j ↦ ?_, hi.1⟩
      by_cases hji : j = i
      · subst j; exact hi.2
      · simpa [R', hji] using h j
  rw [Measure.real, ProbabilityTheory.cond_apply (MeasurableSet.univ_pi hm), hset,
    Measure.pi_pi, Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_prod, ENNReal.toReal_prod]
  change (∏ j, volume.real (R j))⁻¹ * (∏ j, volume.real (R' j)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hprod : (∏ j ∈ Finset.univ.erase i, volume.real (R' j)) =
      ∏ j ∈ Finset.univ.erase i, volume.real (R j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [R', (Finset.mem_erase.mp hj).1]
  rw [hprod, show R' i = E ∩ R i by simp [R']]
  have hπ : 0 < ∏ j ∈ Finset.univ.erase i, volume.real (R j) :=
    Finset.prod_pos fun j _ ↦ hp j
  field_simp [(hp i).ne', hπ.ne']

private theorem box_area {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    volume.real (Icc 0 x ×ˢ Icc 0 y) = x*y := by
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le hx,
    Real.volume_real_Icc_of_le hy]
  simp

/-- The cellwise bound under the uniform law on the allowed part of the square.
The numerator is the *actual* area of the interception event in that allowed set. -/
theorem cell_interception_le {xA yA xB yB q : ℝ}
    (hx : 0 ≤ xB) (hxx : xB ≤ xA) (hy : 0 ≤ yA) (hyy : yA ≤ yB)
    (hAx : xA ≤ 1) (hBy : yB ≤ 1)
    (harea : xA*yA + xB*yB ≤ 1/2) (hcross : xA*yB ≤ q) :
    volume.real ((Ioo xB xA ×ˢ Ioo yA yB) ∩ allowedCell xA yA xB yB) /
      volume.real (allowedCell xA yA xB yB) ≤ 2*q := by
  let Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let R : Set (ℝ × ℝ) := (Icc 0 xA ×ˢ Icc 0 yA) ∪ (Icc 0 xB ×ˢ Icc 0 yB)
  have hR : MeasurableSet R := (measurableSet_Icc.prod measurableSet_Icc).union
    (measurableSet_Icc.prod measurableSet_Icc)
  have hsub : R ⊆ Q := by
    rintro ⟨u,v⟩ (⟨hu,hv⟩ | ⟨hu,hv⟩)
    · exact ⟨⟨hu.1,hu.2.trans hAx⟩,⟨hv.1,hv.2.trans (hyy.trans hBy)⟩⟩
    · exact ⟨⟨hu.1,hu.2.trans (hxx.trans hAx)⟩,⟨hv.1,hv.2.trans hBy⟩⟩
  have hfin : volume Q ≠ ⊤ :=
    ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hden : 1/2 ≤ volume.real (allowedCell xA yA xB yB) := by
    change 1/2 ≤ volume.real (Q \ R)
    rw [measureReal_sdiff hsub hR hfin, show volume.real Q = 1 by
      simpa [Q] using (box_area (x := 1) (y := 1) zero_le_one zero_le_one)]
    have h := measureReal_union_le (μ := (volume : Measure (ℝ × ℝ)))
      (Icc 0 xA ×ˢ Icc 0 yA) (Icc 0 xB ×ˢ Icc 0 yB)
    rw [box_area (hx.trans hxx) hy, box_area hx (hy.trans hyy)] at h
    change _ ≤ 1 - volume.real ((Icc 0 xA ×ˢ Icc 0 yA) ∪ (Icc 0 xB ×ˢ Icc 0 yB))
    linarith
  have hbox : (Ioo xB xA ×ˢ Ioo yA yB) ⊆ (Icc 0 xA ×ˢ Icc 0 yB) :=
    fun _ ⟨hu,hv⟩ ↦ ⟨⟨hx.trans hu.1.le,hu.2.le⟩,⟨hy.trans hv.1.le,hv.2.le⟩⟩
  have hnum := measureReal_mono (μ := (volume : Measure (ℝ × ℝ)))
    (s₁ := (Ioo xB xA ×ˢ Ioo yA yB) ∩ allowedCell xA yA xB yB)
    (inter_subset_left.trans hbox) (IsCompact.measure_lt_top (isCompact_Icc.prod isCompact_Icc)).ne
  rw [box_area (hx.trans hxx) (hy.trans hyy)] at hnum
  apply (div_le_iff₀ (by linarith : 0 < volume.real (allowedCell xA yA xB yB))).mpr
  have hq := (mul_nonneg (hx.trans hxx) (hy.trans hyy)).trans hcross
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hden)]

/-- Conditional probability bounds for individual cells sum, whether or not the cells
are independent under that law. -/
theorem any_interception_le {α ι κ : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] (H : Finset ι) (J : Finset κ) (E : ι × κ → Set α)
    {q : ℝ} (hb : ∀ ij ∈ H ×ˢ J, ν.real (E ij) ≤ q) :
    ν.real (⋃ ij ∈ H ×ˢ J, E ij) ≤ H.card * J.card * q := by
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hb).trans_eq ?_)
  simp [Finset.card_product, mul_assoc]

/-- Quantitative regular-mark version of the area bound. The common-unit total bounds
the ratio of the two totals; no bound on a mixed product is taken as an assumption. -/
theorem regular_cell_interception_le {xA yA xB yB t N YA YB common : ℝ}
    (ht : 0 ≤ t) (hN : 0 < N) (hYA : 0 < YA) (hYB : 0 < YB)
    (hcomA : common ≤ YA) (hcomB : YB/2 ≤ common)
    (hx : 0 ≤ xB) (hxx : xB ≤ xA) (hy : 0 ≤ yA) (hyy : yA ≤ yB)
    (hAx : xA ≤ 1) (hBy : yB ≤ 1) (hwA : xA ≤ 16*t/YA) (hwB : xB ≤ 16*t/YB)
    (huA : yA/YA ≤ 12*t/N) (huB : yB/YB ≤ 12*t/N) (hsmall : 384*t^2/N ≤ 1/2) :
    volume.real ((Ioo xB xA ×ˢ Ioo yA yB) ∩ allowedCell xA yA xB yB) /
      volume.real (allowedCell xA yA xB yB) ≤ 768*t^2/N := by
  have huA' := (div_le_iff₀ hYA).mp huA
  have huB' := (div_le_iff₀ hYB).mp huB
  have same {x y Y : ℝ} (hY : 0 < Y) (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y)
      (hw : x ≤ 16*t/Y) (hu : y ≤ 12*t/N*Y) : x*y ≤ 192*t^2/N := by
    calc
      _ ≤ (16*t/Y) * (12*t/N*Y) :=
        mul_le_mul hw hu hy₀ (hx₀.trans hw)
      _ = _ := by field_simp; ring
  have ha := same hYA (hx.trans hxx) hy hwA huA'
  have hb := same hYB hx (hy.trans hyy) hwB huB'
  have hboth : xA*yA+xB*yB ≤ 1/2 := calc
    _ ≤ 192*t^2/N + 192*t^2/N := add_le_add ha hb
    _ = 384*t^2/N := by ring
    _ ≤ _ := hsmall
  have hratio : YB ≤ 2*YA := by linarith
  have hcross : xA*yB ≤ 384*t^2/N := calc
    _ ≤ (16*t/YA) * (12*t/N*(2*YA)) :=
      mul_le_mul hwA (huB'.trans (mul_le_mul_of_nonneg_left hratio (by positivity)))
        (hy.trans hyy) (by positivity)
    _ = _ := by field_simp; ring
  exact (cell_interception_le hx hxx hy hyy hAx hBy hboth hcross).trans_eq (by ring)

/-- For the union of candidate cells the uniform regular-size saving is 768/t². -/
theorem small_support_interception_le {α ι κ : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (H : Finset ι) (J : Finset κ) (E : ι × κ → Set α)
    {t N : ℝ} (ht : 0 < t) (hN : 0 < N) (hH : (H.card : ℝ) ≤ t^2)
    (hJ : (J.card : ℝ) ≤ N/t^6) (hb : ∀ ij ∈ H ×ˢ J, ν.real (E ij) ≤ 768*t^2/N) :
    ν.real (⋃ ij ∈ H ×ˢ J, E ij) ≤ 768/t^2 := calc
  _ ≤ H.card * J.card * (768*t^2/N) := any_interception_le H J E hb
  _ ≤ t^2 * (N/t^6) * (768*t^2/N) := by gcongr
  _ = _ := by field_simp

/-- The uniform interception bound directly on a fixed spouse-score fiber. The product ranges
over *all* free cells, not just those on the selected cycles. Only candidate cells must
satisfy the rectangle estimates; every other admissible region only needs positive area. -/
theorem fiber_interception_le {ι κ γ : Type*} [Fintype γ]
    (H : Finset ι) (J : Finset κ) (cell : ι × κ → γ)
    (R : γ → Set (ℝ × ℝ)) (hm : ∀ j, MeasurableSet (R j)) (hp : ∀ j, 0 < volume.real (R j))
    (xA yA xB yB : γ → ℝ) {t N YA YB common : ℝ} (ht : 0 < t) (hN : 0 < N)
    (hYA : 0 < YA) (hYB : 0 < YB) (hcomA : common ≤ YA) (hcomB : YB/2 ≤ common)
    (hH : (H.card : ℝ) ≤ t^2) (hJ : (J.card : ℝ) ≤ N/t^6) (hsmall : 384*t^2/N ≤ 1/2)
    (hcells : ∀ ij ∈ H ×ˢ J, let j := cell ij
      R j = allowedCell (xA j) (yA j) (xB j) (yB j) ∧
      0 ≤ xB j ∧ xB j ≤ xA j ∧ 0 ≤ yA j ∧ yA j ≤ yB j ∧ xA j ≤ 1 ∧ yB j ≤ 1 ∧
      xA j ≤ 16*t/YA ∧ xB j ≤ 16*t/YB ∧ yA j/YA ≤ 12*t/N ∧ yB j/YB ≤ 12*t/N) :
    (ProbabilityTheory.cond (Measure.pi (fun _ : γ ↦ (volume : Measure (ℝ × ℝ)))) (univ.pi R)).real
      (⋃ ij ∈ H ×ˢ J, {v | v (cell ij) ∈
        Ioo (xB (cell ij)) (xA (cell ij)) ×ˢ Ioo (yA (cell ij)) (yB (cell ij))}) ≤ 768/t^2 := by
  let base := Measure.pi fun _ : γ ↦ (volume : Measure (ℝ × ℝ))
  have hmass : 0 < (base (univ.pi R)).toReal := by
    rw [show base (univ.pi R) = ∏ j, volume (R j) from Measure.pi_pi _ _,
      ENNReal.toReal_prod]
    exact Finset.prod_pos fun j _ ↦ hp j
  have : IsProbabilityMeasure (ProbabilityTheory.cond base (univ.pi R)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (ENNReal.toReal_pos_iff.mp hmass).1.ne' (ENNReal.toReal_pos_iff.mp hmass).2.ne
  apply small_support_interception_le (ProbabilityTheory.cond base (univ.pi R)) H J _ ht hN hH hJ
  intro ij hij
  rcases hcells ij hij with ⟨heq,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩
  rw [conditional_cell_marginal R hm hp, heq]
  exact regular_cell_interception_le ht.le hN hYA hYB hcomA hcomB
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ hsmall

/-- Two disjoint cycle families cannot both reach 0.9 log L at a retained endpoint.
One union bound suffices; no independence or conditioning on retention. -/
theorem cap_probability_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (forced background total : α → ℝ) {b : ℝ} (hb : 0 < b)
    (h : ∀ x, forced x + background x ≤ total x) :
    ν.real {x | total x ≤ 3/2*b} ≤
      ν.real {x | forced x < 9/10*b} + ν.real {x | background x < 9/10*b} := by
  refine (measureReal_mono (μ := ν) (s₂ := {x | forced x < 9/10*b} ∪ {x | background x < 9/10*b}) ?_).trans
    (measureReal_union_le _ _)
  intro x hx
  by_contra! hn
  change ¬ (forced x < 9/10*b ∨ background x < 9/10*b) at hn
  change total x ≤ 3/2*b at hx
  push Not at hn
  linarith [h x, hn.1, hn.2]

end StableMatchingRefutation
