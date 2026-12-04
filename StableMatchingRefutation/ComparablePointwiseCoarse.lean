module

public import StableMatchingRefutation.ComparableLabelsRows
import all StableMatchingRefutation.TwoMark.PairDensity

/-! # Coarse comparable bound before averaging the female angles

The female minima and moved gaps stay fixed throughout. Moved male rows involve
two Laplace transforms and common male rows only one. -/

@[expose] public section
open MeasureTheory Set StableMarriage
open scoped ENNReal BigOperators
namespace StableMatchingRefutation
noncomputable section
variable {n : ℕ}

private theorem coarse_one_cell (x : ℝ) : 1 - ENNReal.ofReal x ≤ ENNReal.ofReal (Real.exp (-x)) := by
  by_cases hx : 0 ≤ x
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx]
    exact ENNReal.ofReal_le_ofReal (Real.one_sub_le_exp_neg _)
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hx), tsub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith))

private theorem coarse_unit_laplace (a : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-a*x)) ∂unitScoreLaw) = ENNReal.ofReal (pairLaplace a) :=
  (ofReal_integral_eq_lintegral_ofReal (pairLaplace_integrable _) (.of_forall fun _ ↦
    (Real.exp_pos _).le)).symm

private theorem ordered_gap_exp_le (a b : ℝ) :
    (∫⁻ t : ℝ × ℝ in {t | t.1 ≤ t.2},
      ENNReal.ofReal (Real.exp (-a*t.1 - b*(t.2-t.1))) ∂unitScorePairLaw) ≤
      ENNReal.ofReal (pairLaplace a * pairLaplace b) := by
  let V := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let T := (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)
  let D : Set (ℝ × ℝ) := {t | t.1 ≤ t.2}
  let F (t : ℝ × ℝ) := (t.1, t.2-t.1)
  let f (t : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-a*t.1 - b*t.2))
  have hF : MeasurePreserving F V V := by
    exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (measurable_snd.sub measurable_fst)
      (.of_forall fun x ↦ by simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure ℝ) (-x)).map_eq)
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_snd
  have hT : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have hsub : D ∩ T ⊆ F ⁻¹' T := by
    rintro ⟨x,y⟩ ⟨ho,hx,hy⟩
    exact ⟨hx, sub_nonneg.mpr ho, (sub_le_self _ hx.1).trans hy.2⟩
  have hu : unitScorePairLaw = V.restrict T := Measure.prod_restrict _ _
  have hf : Measurable f := by dsimp [f]; fun_prop
  change (∫⁻ t in D, f (F t) ∂unitScorePairLaw) ≤ _
  calc
    _ = ∫⁻ t in D ∩ T, f (F t) ∂V := by rw [hu, Measure.restrict_restrict hD]
    _ ≤ ∫⁻ t in F ⁻¹' T, f (F t) ∂V := lintegral_mono_set hsub
    _ = ∫⁻ t, f t ∂unitScorePairLaw := by rw [hu]; exact hF.setLIntegral_comp_preimage hT hf
    _ = _ := by
      have hf' (t : ℝ × ℝ) : f t =
          ENNReal.ofReal (Real.exp (-a*t.1)) * ENNReal.ofReal (Real.exp (-b*t.2)) := by
        dsimp [f]; rw [sub_eq_add_neg, neg_mul, ← neg_mul b, Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp_rw [hf']
      rw [unitScorePairLaw, lintegral_prod_mul
        (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-a*x)))
        (g := fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-b*x))) (by fun_prop) (by fun_prop),
        coarse_unit_laplace, coarse_unit_laplace, ENNReal.ofReal_mul (pairLaplace_nonneg _)]

private theorem coarse_raw_row {μ ν : Matching n} (y : ComparableRows n) (i : Fin n) (t : ℝ × ℝ)
    (W w : Fin n → ℝ) (hW : ∀ j, comparableWorse μ.symm ν.symm j (y j) = W j)
    (hw : ∀ j, (y j).1 = w j) :
    comparableRawRow μ ν y i t ≤ ENNReal.ofReal (Real.exp
      (-(pairUnmarkedRowSum μ ν i W) * t.1 -
        (pairUnmarkedRowSum μ ν i w) * (comparableWorse μ ν i t - t.1))) := by
  let R := comparableRowOff μ ν i
  have hR : R = Finset.univ \ pairOmittedWomen μ ν i := by
    ext j
    simp [R, comparableRowOff, JointSpouseCell, pairOmittedWomen, eq_comm]
  let g (j : Fin n) := t.1 * W j + (comparableWorse μ ν i t - t.1) * w j
  unfold comparableRawRow
  simp_rw [hW, hw]
  change (∏ j ∈ R, (1 - ENNReal.ofReal (g j))) ≤ _
  calc
    _ ≤ ∏ j ∈ R, ENNReal.ofReal (Real.exp (-(g j))) :=
      Finset.prod_le_prod fun j _ ↦ coarse_one_cell _
    _ = _ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
        Finset.sum_neg_distrib, hR]
      congr 2
      dsimp [g, pairUnmarkedRowSum]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

/-- The fixed-label comparable envelope is valid pointwise in the full admissible
female minimum and gap arrays. In particular these arrays may carry an arbitrary
additional measurable cutoff before they are integrated. -/
theorem comparableGapRowProduct_le_coarse (μ ν : Matching n) (w : Fin n → ℝ)
    (z : PairMovedWoman μ ν → ℝ) (hw : ∀ j, w j ∈ Icc 0 1)
    (hz : ∀ j, 0 ≤ z j) (hwz : ∀ j : PairMovedWoman μ ν, w j.val + z j ≤ 1) :
    comparableGapRowProduct μ ν (w,z) ≤ ENNReal.ofReal (Real.exp 48 *
      pairLaplace ((∑ j, w j) + ∑ j, z j)^n *
      pairLaplace (∑ j, w j)^(Fintype.card (PairMovedMan μ ν))) := by
  classical
  let g (j : Fin n) := if hj : μ.symm j ≠ ν.symm j then z ⟨j,hj⟩ else 0
  let W (j : Fin n) := w j + g j
  let y := comparableFemaleFromGaps μ ν (w,z)
  let a (i : Fin n) := pairUnmarkedRowSum μ ν i W
  let b (i : Fin n) := pairUnmarkedRowSum μ ν i w
  let I := Finset.univ.filter (fun i ↦ μ i ≠ ν i)
  have hW (j : Fin n) : comparableWorse μ.symm ν.symm j (y j) = W j := by
    by_cases h : μ.symm j = ν.symm j <;> simp [y, comparableFemaleFromGaps, comparableWorse, g, W, h]
  have hU (j : Fin n) : W j ∈ Icc 0 1 := by
    by_cases hj : μ.symm j ≠ ν.symm j
    · simp only [W,g,dite_eq_left hj, Set.mem_Icc]
      exact ⟨add_nonneg (hw j).1 (hz ⟨j,hj⟩), hwz ⟨j,hj⟩⟩
    · simpa only [W,g,dite_eq_right hj,add_zero] using hw j
  have hsum : ∑ j, W j = (∑ j, w j) + ∑ j, z j := by
    rw [show (∑ j, W j) = _ from Finset.sum_add_distrib]
    congr 1
    calc
      (∑ j, g j) = ∑ j with μ.symm j ≠ ν.symm j, g j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [g, hj]
      _ = ∑ j : PairMovedWoman μ ν, g j.val := Finset.sum_subtype _ (by simp) _
      _ = _ := Finset.sum_congr rfl fun j _ ↦ by simp [g, j.property]
  have hcard : I.card = Fintype.card (PairMovedMan μ ν) :=
    (Fintype.card_subtype _).symm
  let row (i : Fin n) := ∫⁻ t in comparableRowDomain μ ν i, comparableRawRow μ ν y i t
    ∂unitScorePairLaw
  have hrow (i : Fin n) : row i ≤ ENNReal.ofReal (pairLaplace (a i) *
      (if i ∈ I then pairLaplace (b i) else 1)) := by
    have hr (t : ℝ × ℝ) := coarse_raw_row y i t W w hW (fun _ ↦ rfl)
    by_cases hi : μ i = ν i
    · have hn : i ∉ I := by simp [I,hi]
      have hD : comparableRowDomain μ ν i = univ := by ext t; simp [comparableRowDomain, comparableWorse, hi]
      rw [ite_eq_right hn, mul_one]
      dsimp only [row]
      rw [hD, Measure.restrict_univ]
      calc
        _ ≤ ∫⁻ t : ℝ × ℝ, ENNReal.ofReal (Real.exp (-(a i)*t.1)) ∂unitScorePairLaw :=
          lintegral_mono fun t ↦ by simpa [a, comparableWorse, hi] using hr t
        _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-(a i)*t)) ∂unitScoreLaw :=
          (measurePreserving_fst (μ := unitScoreLaw) (ν := unitScoreLaw)).lintegral_comp
            (f := fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(a i)*t))) (by fun_prop)
        _ = _ := coarse_unit_laplace _
    · have hiI : i ∈ I := by simp [I,hi]
      have hD : comparableRowDomain μ ν i = {t : ℝ × ℝ | t.1 ≤ t.2} := by
        ext t; simp [comparableRowDomain, comparableWorse, hi]
      rw [ite_eq_left hiI]
      dsimp only [row]
      rw [hD]
      exact (lintegral_mono fun t ↦ by
        simpa only [a,b,comparableWorse,ite_eq_right hi] using hr t).trans (ordered_gap_exp_le (a i) (b i))
  have h₀ := pairLaplace_unmarkedRowSum_product μ ν Finset.univ hU
  have h₁ := pairLaplace_unmarkedRowSum_product μ ν I hw
  simp only [Finset.card_univ, Fintype.card_fin, hsum] at h₀
  rw [hcard] at h₁
  change ∏ i, row i ≤ _
  calc
    _ ≤ _ := Finset.prod_le_prod fun i _ ↦ hrow i
    _ = ENNReal.ofReal ((∏ i, pairLaplace (a i)) * ∏ i ∈ I, pairLaplace (b i)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg, Finset.prod_mul_distrib, Finset.prod_ite_mem,
        Finset.univ_inter]
      exact fun i _ ↦ mul_nonneg (pairLaplace_nonneg _) (by split <;> simp [pairLaplace_nonneg])
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul h₀ h₁ (Finset.prod_nonneg fun _ _ ↦ pairLaplace_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg (pairLaplace_nonneg _) _))).trans_eq ?_
      rw [show (48 : ℝ) = 24+24 by norm_num, Real.exp_add]
      ring

end
end StableMatchingRefutation
