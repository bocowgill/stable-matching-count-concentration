module

public import StableMatchingRefutation.ComparableLabelsIntegral

/-! # The exact factorization into independent male-row integrals

The first uniform coordinate of a row is the better spouse score. The second is
used only if that row changes spouses. Thus unchanged rows are integrated once.
-/

@[expose] public section

open MeasureTheory StableMarriage Set
open scoped ENNReal

namespace StableMatchingRefutation
noncomputable section
variable {n : ℕ}

abbrev ComparableRows (n : ℕ) := Fin n → ℝ × ℝ

def comparableRowsLaw (n : ℕ) : Measure (ComparableRows n) := Measure.pi fun _ ↦ unitScorePairLaw

instance : IsProbabilityMeasure (comparableRowsLaw n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ unitScorePairLaw))

private def forgetDummy (μ ν : Matching n) (r : ComparableRows n) :
    PairOrderedSpouseArrays n (PairMovedMan μ ν) := (fun i ↦ (r i).1, fun i ↦ (r i.val).2)

private theorem measurePreserving_forgetDummy (μ ν : Matching n) :
    MeasurePreserving (forgetDummy μ ν) (comparableRowsLaw n)
      (pairOrderedSpouseLaw n (PairMovedMan μ ν)) := by
  let R := Measure.pi fun _ : Fin n ↦ unitScoreLaw
  have h : MeasurePreserving (fun f : Fin n → ℝ ↦ fun i : PairMovedMan μ ν ↦ f i.val)
      R (Measure.pi fun _ ↦ unitScoreLaw) :=
    (measurePreserving_fst (μ := Measure.pi fun _ : PairMovedMan μ ν ↦ unitScoreLaw)
      (ν := Measure.pi fun _ : {i : Fin n // ¬μ i ≠ ν i} ↦ unitScoreLaw)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ unitScoreLaw) (fun i ↦ μ i ≠ ν i))
  exact ((MeasurePreserving.id R).prod h).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ ↦ unitScoreLaw)
      (fun _ ↦ unitScoreLaw))

private def unpackPair (μ ν : Matching n) (z : ComparableRows n × ComparableRows n) :
    JointSpouseScores μ ν := (pairSplitSpouseScores μ ν Finset.univ Finset.univ).symm
      (forgetDummy μ ν z.1, forgetDummy μ.symm ν.symm z.2)

private theorem measurePreserving_unpackPair (μ ν : Matching n) :
    MeasurePreserving (unpackPair μ ν) ((comparableRowsLaw n).prod (comparableRowsLaw n))
      (jointSpouseScoreLaw μ ν) :=
  ((measurePreserving_pairSplitSpouseScores μ ν Finset.univ Finset.univ).symm _).comp
    ((measurePreserving_forgetDummy μ ν).prod (measurePreserving_forgetDummy μ.symm ν.symm))

/-- Reuse the better spouse's score for an unchanged spouse rather than charging it twice. -/
def comparableWorse (μ ν : Matching n) (i : Fin n) (t : ℝ × ℝ) : ℝ :=
  if μ i = ν i then t.1 else t.2

private theorem thresholds_unpack (μ ν : Matching n) (x y : ComparableRows n) :
    let d := unpackPair μ ν (x,y)
    (∀ i, jointManSpouseScoreLeft d i = (x i).1) ∧
    (∀ i, jointManSpouseScoreRight d i = comparableWorse μ ν i (x i)) ∧
    (∀ j, jointWomanSpouseScoreRight d j = (y j).1) ∧
    (∀ j, jointWomanSpouseScoreLeft d j = comparableWorse μ.symm ν.symm j (y j)) := by
  let e := pairSplitSpouseScores μ ν Finset.univ Finset.univ
  let d := unpackPair μ ν (x,y)
  have he : e d = (forgetDummy μ ν x, forgetDummy μ.symm ν.symm y) := e.apply_symm_apply _
  have hML (i) : jointManSpouseScoreLeft d i = (x i).1 := by
    have h := pairSplitSpouseScores_male_first μ ν Finset.univ Finset.univ d i
    change (e d).1.1 i = _ at h
    simpa [he, forgetDummy] using h.symm
  have hWR (j) : jointWomanSpouseScoreRight d j = (y j).1 := by
    have h := pairSplitSpouseScores_female_first μ ν Finset.univ Finset.univ d j
    change (e d).2.1 j = _ at h
    simpa [he, forgetDummy] using h.symm
  refine ⟨hML, fun i ↦ ?_, hWR, fun j ↦ ?_⟩
  · by_cases hi : μ i = ν i
    · simpa only [comparableWorse, ite_eq_left hi] using
        (jointManSpouseScoreLeft_eq_right d hi).symm.trans (hML i)
    · have h := pairSplitSpouseScores_male_second μ ν Finset.univ Finset.univ d ⟨i,hi⟩
      change (e d).1.2 ⟨i,hi⟩ = _ at h
      simpa [he, forgetDummy, comparableWorse, hi] using h.symm
  · by_cases hj : μ.symm j = ν.symm j
    · have heq : jointWomanSpouseScoreLeft d j = jointWomanSpouseScoreRight d j :=
        congrArg (fun q : JointSpouseIndex μ ν ↦ (d q).2) (Subtype.ext (Prod.ext hj rfl))
      simpa only [comparableWorse, ite_eq_left hj] using heq.trans (hWR j)
    · have h := pairSplitSpouseScores_female_second μ ν Finset.univ Finset.univ d ⟨j,hj⟩
      change (e d).2.2 ⟨j,hj⟩ = _ at h
      simpa [he, forgetDummy, comparableWorse, hj] using h.symm

/-- Raw score pairs in a moved row lie in the ordered triangle; a common row is unrestricted. -/
def comparableRowDomain (μ ν : Matching n) (i : Fin n) : Set (ℝ × ℝ) :=
  {t | t.1 ≤ comparableWorse μ ν i t}

/-- All admissible women in row i; neither spouse cell occurs. -/
def comparableRowOff (μ ν : Matching n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ¬JointSpouseCell μ ν (i,j)

/-- Fixed female scores y: the smaller coordinate is the right spouse score and the
larger is the left spouse score, coinciding at common spouses. -/
def comparableRawRow (μ ν : Matching n) (y : ComparableRows n) (i : Fin n) (t : ℝ × ℝ) : ℝ≥0∞ :=
  ∏ j ∈ comparableRowOff μ ν i, (1 - ENNReal.ofReal
    (t.1 * comparableWorse μ.symm ν.symm j (y j) +
      (comparableWorse μ ν i t - t.1) * (y j).1))

private theorem measurable_comparableWorse (μ ν : Matching n) (i : Fin n) :
    Measurable (comparableWorse μ ν i) := by
  change Measurable (fun t : ℝ × ℝ ↦ if μ i = ν i then t.1 else t.2)
  by_cases hi : μ i = ν i
  · simpa only [ite_eq_left hi] using (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
  · simpa only [ite_eq_right hi] using (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))

private theorem measurableSet_rowDomain (μ ν : Matching n) (i : Fin n) :
    MeasurableSet (comparableRowDomain μ ν i) :=
  measurableSet_le measurable_fst (measurable_comparableWorse μ ν i)

private theorem measurable_rawRow (μ ν : Matching n) (y : ComparableRows n) (i : Fin n) :
    Measurable (comparableRawRow μ ν y i) := by
  unfold comparableRawRow
  refine Finset.measurable_prod _ fun j _ ↦ measurable_const.sub (ENNReal.measurable_ofReal.comp ?_)
  exact (measurable_fst.mul_const _).add (((measurable_comparableWorse μ ν i).sub
    measurable_fst).mul_const _)

private theorem rawRows_prod (μ ν : Matching n) (x y : ComparableRows n) :
    comparableCellProduct (unpackPair μ ν (x,y)) = ∏ i, comparableRawRow μ ν y i (x i) := by
  let d := unpackPair μ ν (x,y)
  obtain ⟨hx,hX,hy,hY⟩ := thresholds_unpack μ ν x y
  let f (q : ScorePairIndex n) := 1 - ENNReal.ofReal (comparableCellArea d q.1 q.2)
  change (∏ q : JointOffSpouseIndex μ ν, f q.val) = _
  rw [← Finset.prod_subtype (Finset.univ.filter fun q ↦ ¬ JointSpouseCell μ ν q)
    (fun q ↦ by simp) f, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [comparableRawRow, comparableRowOff, Finset.prod_filter, f, comparableCellArea,
    d, hx, hX, hy, hY]

private theorem orientation_unpack (μ ν : Matching n) (x y : ComparableRows n) :
    unpackPair μ ν (x,y) ∈ jointSpouseOrientation Finset.univ Finset.univ ↔
      (∀ i, x i ∈ comparableRowDomain μ ν i) ∧ (∀ j, y j ∈ comparableRowDomain μ.symm ν.symm j) := by
  obtain ⟨hx,hX,hy,hY⟩ := thresholds_unpack μ ν x y
  simp [jointSpouseOrientation, hx, hX, hy, hY, comparableRowDomain]

private theorem measurable_comparableCellProduct (μ ν : Matching n) :
    Measurable (@comparableCellProduct n μ ν) := by
  unfold comparableCellProduct comparableCellArea jointManSpouseScoreLeft jointWomanSpouseScoreLeft
    jointManSpouseScoreRight jointWomanSpouseScoreRight
  fun_prop

private theorem lintegral_independent_rows (F : Fin n → ℝ × ℝ → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ x, ∏ i, F i (x i) ∂comparableRowsLaw n) =
      ∏ i, ∫⁻ t, F i t ∂unitScorePairLaw := by
  unfold comparableRowsLaw
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
    (ProbabilityTheory.iIndepFun_pi fun i ↦ (hF i).aemeasurable)
    (fun i ↦ (hF i).comp (measurable_pi_apply i))]
  exact Finset.prod_congr rfl fun i _ ↦ (measurePreserving_eval
    (fun _ : Fin n ↦ unitScorePairLaw) i).lintegral_comp (hF i)

/-- Exact Fubini factorization into the raw score triangles. All dependence across male
rows is carried by the outer female scores; nothing independent is assumed after conditioning. -/
theorem measure_full_orientation_eq_rows (μ ν : Matching n) :
    continuousScoreLaw n (twoStableOrientationEvent μ ν Finset.univ Finset.univ) =
      ∫⁻ y in {y : ComparableRows n | ∀ j, y j ∈ comparableRowDomain μ.symm ν.symm j},
        ∏ i : Fin n, ∫⁻ t in comparableRowDomain μ ν i,
          comparableRawRow μ ν y i t ∂unitScorePairLaw ∂comparableRowsLaw n := by
  classical
  let C := jointSpouseOrientation (μ := μ) (ν := ν) Finset.univ Finset.univ
  let Y := {y : ComparableRows n | ∀ j, y j ∈ comparableRowDomain μ.symm ν.symm j}
  have hC : MeasurableSet C := measurableSet_jointSpouseOrientation μ ν _ _
  have hY : MeasurableSet Y := by
    dsimp only [Y]
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_rowDomain μ.symm ν.symm j).preimage (measurable_pi_apply j)
  let H := C.indicator (@comparableCellProduct n μ ν)
  have hH : Measurable H := (measurable_comparableCellProduct μ ν).indicator hC
  rw [measure_full_orientation_eq_cell_product, ← lintegral_indicator hC,
    ← (measurePreserving_unpackPair μ ν).lintegral_comp hH]
  change (∫⁻ z, H (unpackPair μ ν z) ∂((comparableRowsLaw n).prod (comparableRowsLaw n))) = _
  rw [lintegral_prod_symm' (fun z ↦ H (unpackPair μ ν z))
    (hH.comp (measurePreserving_unpackPair μ ν).measurable),
    ← lintegral_indicator hY]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ Y
  · rw [Set.indicator_of_mem hy]
    let F (i : Fin n) := (comparableRowDomain μ ν i).indicator (comparableRawRow μ ν y i)
    have hF i : Measurable (F i) := (measurable_rawRow μ ν y i).indicator
      (measurableSet_rowDomain μ ν i)
    calc
      _ = ∫⁻ x, ∏ i, F i (x i) ∂comparableRowsLaw n := by
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : ∀ i, x i ∈ comparableRowDomain μ ν i
        · rw [show H (unpackPair μ ν (x,y)) = comparableCellProduct (unpackPair μ ν (x,y)) from
            Set.indicator_of_mem ((orientation_unpack μ ν x y).mpr ⟨hx,hy⟩) _, rawRows_prod]
          exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i) _).symm
        · have hc : unpackPair μ ν (x,y) ∉ C := fun h ↦ hx ((orientation_unpack μ ν x y).mp h).1
          rw [show H (unpackPair μ ν (x,y)) = 0 from Set.indicator_of_notMem hc _]
          obtain ⟨i,hi⟩ := not_forall.mp hx
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
      _ = _ := by
        rw [lintegral_independent_rows F hF]
        exact Finset.prod_congr rfl fun i _ ↦ lintegral_indicator (measurableSet_rowDomain μ ν i) _
  · rw [Set.indicator_of_notMem hy]
    apply (lintegral_congr fun x ↦ ?_).trans lintegral_zero
    exact Set.indicator_of_notMem (fun h ↦ hy ((orientation_unpack μ ν x y).mp h).2) _

/-- Build the full pair of female thresholds from one minimum per woman and one gap
per moved woman. A common spouse has exactly zero gap. -/
def comparableFemaleFromGaps (μ ν : Matching n)
    (p : PairOrderedSpouseArrays n (PairMovedWoman μ ν)) : ComparableRows n :=
  fun j ↦ (p.1 j, if hj : μ.symm j ≠ ν.symm j then p.1 j + p.2 ⟨j,hj⟩ else p.1 j)

private theorem measurable_femaleFromGaps (μ ν : Matching n) :
    Measurable (comparableFemaleFromGaps μ ν) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : μ.symm j ≠ ν.symm j
  · simp only [comparableFemaleFromGaps, dite_eq_left hj]
    fun_prop
  · simp only [comparableFemaleFromGaps, dite_eq_right hj]
    fun_prop

/-- The exact male-row contribution as a function of the independent female minima and gaps
before radial decomposition. -/
def comparableGapRowProduct (μ ν : Matching n)
    (p : PairOrderedSpouseArrays n (PairMovedWoman μ ν)) : ℝ≥0∞ :=
  ∏ i : Fin n, ∫⁻ t in comparableRowDomain μ ν i,
    comparableRawRow μ ν (comparableFemaleFromGaps μ ν p) i t ∂unitScorePairLaw

theorem measurable_comparableGapRowProduct (μ ν : Matching n) : Measurable (comparableGapRowProduct μ ν) := by
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  apply Measurable.lintegral_prod_right' (ν := unitScorePairLaw.restrict (comparableRowDomain μ ν i))
    (f := fun z ↦ comparableRawRow μ ν (comparableFemaleFromGaps μ ν z.1) i z.2)
  unfold comparableRawRow
  refine Finset.measurable_prod _ fun j _ ↦ measurable_const.sub (ENNReal.measurable_ofReal.comp ?_)
  have hy : Measurable (fun z : PairOrderedSpouseArrays n (PairMovedWoman μ ν) × (ℝ × ℝ) ↦
      comparableFemaleFromGaps μ ν z.1 j) :=
    (measurable_pi_apply j).comp ((measurable_femaleFromGaps μ ν).comp measurable_fst)
  exact ((measurable_fst.comp measurable_snd).mul
    ((measurable_comparableWorse μ.symm ν.symm j).comp hy)).add
    ((((measurable_comparableWorse μ ν i).comp measurable_snd).sub (measurable_fst.comp measurable_snd)).mul
      (measurable_fst.comp hy))

/-- Outer integral in the compressed format: exactly n minimum coordinates and k gap
coordinates. The cutoff upper bound of one is still present in their joint law. -/
theorem measure_full_orientation_eq_compressed_rows (μ ν : Matching n) :
    continuousScoreLaw n (twoStableOrientationEvent μ ν Finset.univ Finset.univ) =
      ∫⁻ y in pairOrderedArraySet (fun w : PairMovedWoman μ ν ↦ w.val),
        comparableGapRowProduct μ ν (y.1, fun w ↦ y.2 w - y.1 w.val)
          ∂pairOrderedSpouseLaw n (PairMovedWoman μ ν) := by
  classical
  let T := pairOrderedArraySet (fun w : PairMovedWoman μ ν ↦ w.val)
  let g (p : PairOrderedSpouseArrays n (PairMovedWoman μ ν)) :=
    (p.1, fun w : PairMovedWoman μ ν ↦ p.2 w - p.1 w.val)
  have hT : MeasurableSet T := by
    dsimp only [T, pairOrderedArraySet]
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ ↦ measurableSet_le
      ((measurable_pi_apply _).comp measurable_fst) ((measurable_pi_apply _).comp measurable_snd)
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have hpre : forgetDummy μ.symm ν.symm ⁻¹' T =
      {y : ComparableRows n | ∀ j, y j ∈ comparableRowDomain μ.symm ν.symm j} := by
    ext y
    change (∀ w : PairMovedWoman μ ν, (y w.val).1 ≤ (y w.val).2) ↔ _
    constructor
    · intro h j
      by_cases hj : μ.symm j = ν.symm j
      · simp [comparableRowDomain, comparableWorse, hj]
      · simpa [comparableRowDomain, comparableWorse, hj] using h ⟨j,hj⟩
    · intro h w
      simpa [comparableRowDomain, comparableWorse, w.property] using h w.val
  have hh := (measurePreserving_forgetDummy μ.symm ν.symm).setLIntegral_comp_preimage hT
    ((measurable_comparableGapRowProduct μ ν).comp hg)
  rw [hpre] at hh
  rw [measure_full_orientation_eq_rows]
  refine (lintegral_congr fun y ↦ ?_).trans hh
  let Y := comparableFemaleFromGaps μ ν (g (forgetDummy μ.symm ν.symm y))
  have hY (j : Fin n) : comparableWorse μ.symm ν.symm j (Y j) =
      comparableWorse μ.symm ν.symm j (y j) := by
    by_cases hj : μ.symm j = ν.symm j <;>
      simp [Y, comparableFemaleFromGaps, comparableWorse, g, forgetDummy, hj]
  change _ = ∏ i, ∫⁻ t in comparableRowDomain μ ν i, comparableRawRow μ ν Y i t ∂unitScorePairLaw
  refine Finset.prod_congr rfl fun i _ ↦ lintegral_congr fun t ↦ ?_
  simp only [comparableRawRow, hY]
  rfl

end
end StableMatchingRefutation
