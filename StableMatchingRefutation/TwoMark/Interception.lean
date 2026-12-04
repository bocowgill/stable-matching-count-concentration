module

public import StableMatchingRefutation.TwoMark.CommonRows
public import StableMatchingRefutation.SingleMark

/-! # Interceptors on the actual jointly stable score fiber

The spouse scores may be fixed before checking the cap. Off both matchings,
the two stability tests leave the normalized area of the allowed region. -/

@[expose] public section

open MeasureTheory Set StableMarriage
open scoped ENNReal

namespace StableMatchingRefutation

/-- The boundaries of the two blocking rectangles have zero area. Thus the strict
score model and the closed-rectangle convention of `allowedCell` agree as measures. -/
theorem unitPair_restrict_joint_eq_area (a b c e : ℝ) :
    unitScorePairLaw.restrict (jointNonblockingScoreCell a b c e) =
      volume.restrict (allowedCell a b c e) := by
  rw [unitScorePairLaw, unitScoreLaw, Measure.prod_restrict, ← Measure.volume_eq_prod,
    Measure.restrict_restrict (measurableSet_jointNonblockingScoreCell ..)]
  apply Measure.restrict_congr_set
  have hfst (z : ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ z := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ s : ℝ ∂volume, s ≠ z by rw [ae_iff]; simp)
  have hsnd (z : ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ z := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ s : ℝ ∂volume, s ≠ z by rw [ae_iff]; simp)
  filter_upwards [hfst a, hfst c, hsnd b, hsnd e] with p ha hc hb he
  apply propext
  simp only [jointNonblockingScoreCell, nonblockingScoreCell, allowedCell, mem_inter_iff,
    mem_prod, mem_compl_iff, mem_sdiff, mem_union, mem_Iio, mem_Icc]
  grind

/-- The thresholds fixed by A and B give the genuine (not post-cap) area law
on every free cell. -/
theorem jointOffSpouse_cell_area {n : ℕ} {A B : Matching n} (d : JointSpouseScores A B)
    (q : JointOffSpouseIndex A B) :
    jointOffSpouseCellLaw d q = volume.restrict
      (allowedCell (jointManSpouseScoreLeft d q.val.1) (jointWomanSpouseScoreLeft d q.val.2)
        (jointManSpouseScoreRight d q.val.1) (jointWomanSpouseScoreRight d q.val.2)) :=
  unitPair_restrict_joint_eq_area .. 

/-- If the fixed spouse scores admit joint stability, the normalized law evaluated at
one cell is its area fraction. This is independent of the rest of the array. -/
theorem jointOffSpouse_coordinate_real {n : ℕ} {A B : Matching n} (d : JointSpouseScores A B)
    (hpos : jointOffSpouseScoreLaw A B (jointOffSpouseNonblocking d) ≠ 0)
    (q : JointOffSpouseIndex A B) (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) :
    let R := allowedCell (jointManSpouseScoreLeft d q.val.1) (jointWomanSpouseScoreLeft d q.val.2)
      (jointManSpouseScoreRight d q.val.1) (jointWomanSpouseScoreRight d q.val.2)
    (jointOffSpouseProbabilityLaw d).real {v | v q ∈ E} =
      volume.real (E ∩ R) / volume.real R := by
  intro R
  have hi (j : JointOffSpouseIndex A B) : IsProbabilityMeasure (normalizedJointOffSpouseCellLaw d j) := by
    rw [jointOffSpouseScoreLaw_nonblocking] at hpos
    constructor
    rw [normalizedJointOffSpouseCellLaw, Measure.smul_apply,smul_eq_mul,
      ENNReal.inv_mul_cancel _ (measure_ne_top _ _)]
    rw [jointOffSpouseCellLaw, Measure.restrict_apply_univ]
    exact Finset.prod_ne_zero_iff.mp hpos j (Finset.mem_univ j)
  rw [jointOffSpouseProbabilityLaw_eq_pi]
  change (Measure.pi _).real ((fun v : JointOffSpouseScores A B ↦ v q) ⁻¹' E) = _
  rw [(measurePreserving_eval (normalizedJointOffSpouseCellLaw d) q).measureReal_preimage hE.nullMeasurableSet,
    Measure.real,normalizedJointOffSpouseCellLaw,Measure.smul_apply,smul_eq_mul,jointOffSpouse_cell_area,
    Measure.restrict_apply_univ, Measure.restrict_apply hE, ENNReal.toReal_mul,ENNReal.toReal_inv]
  exact inv_mul_eq_div _ _

/-- A raw rank-interception rectangle in the free array; matched cells cannot intercept. -/
noncomputable def offSpouseInterceptor {n : ℕ} {A B : Matching n} (d : JointSpouseScores A B)
    (ij : Fin n × Fin n) : Set (JointOffSpouseScores A B) :=
  if h : JointSpouseCell A B ij then ∅ else
    {v | v ⟨ij,h⟩ ∈ Ioo (jointManSpouseScoreRight d ij.1) (jointManSpouseScoreLeft d ij.1) ×ˢ
      Ioo (jointWomanSpouseScoreLeft d ij.2) (jointWomanSpouseScoreRight d ij.2)}

/-- The score tests used by the cap, written solely in terms of the spouse thresholds. -/
def markRegularAt {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  (logSize n)^4 ≤ ∑ j, y j ∧ (∀ i, x i ≤ 16*logSize n / ∑ j, y j) ∧
    ∀ j, y j / (∑ k, y k) ≤ 12*logSize n/n

theorem markRegularAt_left_iff {n : ℕ} (A B : Matching n) (x : ScoreProfile n) :
    markRegularAt (jointManSpouseScoreLeft (splitTwoMatchingScores A B x).1)
      (jointWomanSpouseScoreLeft (splitTwoMatchingScores A B x).1) ↔ Regular x A := by
  simp only [markRegularAt,Regular,unitTotal,jointManSpouseScoreLeft_split,jointWomanSpouseScoreLeft_split]

theorem markRegularAt_right_iff {n : ℕ} (A B : Matching n) (x : ScoreProfile n) :
    markRegularAt (jointManSpouseScoreRight (splitTwoMatchingScores A B x).1)
      (jointWomanSpouseScoreRight (splitTwoMatchingScores A B x).1) ↔ Regular x B := by
  simp only [markRegularAt,Regular,unitTotal,jointManSpouseScoreRight_split,jointWomanSpouseScoreRight_split]

/-- When noncommon labels carry at most half the right mass, the two endpoint totals
differ by at most a factor of two in the direction needed for interception. -/
private theorem jointRightTotal_le_twice_left {n : ℕ} {A B : Matching n}
    (d : JointSpouseScores A B)
    (hL : ∀ j, 0 ≤ jointWomanSpouseScoreLeft d j)
    (hr : markRegularAt (jointManSpouseScoreRight d) (jointWomanSpouseScoreRight d))
    (hY : 0 < ∑ j, jointWomanSpouseScoreRight d j)
    (hc : ((commonMatchingLabels A B)ᶜ.card : ℝ) * (12 * logSize n / n) ≤ 1 / 2) :
    (∑ j, jointWomanSpouseScoreRight d j) / 2 ≤ ∑ j, jointWomanSpouseScoreLeft d j := by
  classical
  let C := commonMatchingLabels A B
  let y (i : Fin n) := jointWomanSpouseScoreRight d (B i)
  let z (i : Fin n) := jointWomanSpouseScoreLeft d (A i)
  let Y := ∑ j, jointWomanSpouseScoreRight d j
  have sy : ∑ i, y i = Y := Equiv.sum_comp B (jointWomanSpouseScoreRight d)
  have sz : ∑ i, z i = ∑ j, jointWomanSpouseScoreLeft d j := Equiv.sum_comp A (jointWomanSpouseScoreLeft d)
  have heq : ∑ i ∈ C, y i = ∑ i ∈ C, z i := by
    apply Finset.sum_congr rfl
    intro i hi
    have eq := mem_commonMatchingLabels.mp hi
    simp only [y, z, jointWomanSpouseScoreLeft, jointWomanSpouseScoreRight, Equiv.symm_apply_apply]
    congr 2
    exact Subtype.ext (Prod.ext rfl eq.symm)
  have hout : ∑ i ∈ Cᶜ, y i ≤ Y / 2 := calc
    _ ≤ ∑ _i ∈ Cᶜ, 12 * logSize n / n * Y :=
      Finset.sum_le_sum fun i _ ↦ (div_le_iff₀ hY).1 (hr.2.2 (B i))
    _ = (Cᶜ.card * (12 * logSize n / n)) * Y := by simp [mul_assoc]
    _ ≤ (1 / 2) * Y := mul_le_mul_of_nonneg_right hc hY.le
    _ = _ := by ring
  have hin : ∑ i ∈ C, z i ≤ ∑ i, z i :=
    Finset.sum_le_univ_sum_of_nonneg (fun i ↦ hL (A i))
  have hsplit := C.sum_add_sum_compl y
  rw [sy, heq] at hsplit
  rw [sz] at hin
  change Y / 2 ≤ _
  linarith

/-- On the actual normalized two-mark fiber, a free-cell interception costs at most
`768 * logSize n ^ 2 / n`. A cell on either matching, or with the opposite orientation,
has an empty interception rectangle. -/
theorem jointOffSpouse_interceptor_le {n : ℕ} {A B : Matching n} (d : JointSpouseScores A B)
    (hpos : jointOffSpouseScoreLaw A B (jointOffSpouseNonblocking d) ≠ 0)
    (ht : 0 < logSize n) (hN : 0 < (n : ℝ))
    (regA : markRegularAt (jointManSpouseScoreLeft d) (jointWomanSpouseScoreLeft d))
    (regB : markRegularAt (jointManSpouseScoreRight d) (jointWomanSpouseScoreRight d))
    (hd : (∀ i, jointManSpouseScoreLeft d i ∈ Ico 0 1) ∧
      (∀ i, jointManSpouseScoreRight d i ∈ Ico 0 1) ∧
      (∀ j, jointWomanSpouseScoreLeft d j ∈ Icc 0 1) ∧
      (∀ j, jointWomanSpouseScoreRight d j ∈ Icc 0 1))
    (hc : ((commonMatchingLabels A B)ᶜ.card : ℝ) * (12 * logSize n / n) ≤ 1 / 2)
    (hsmall : 384 * logSize n ^ 2 / n ≤ 1 / 2) (ij : Fin n × Fin n) :
    (jointOffSpouseProbabilityLaw d).real (offSpouseInterceptor d ij) ≤
      768 * logSize n ^ 2 / n := by
  have hYA := (pow_pos ht 4).trans_le regA.1
  have hYB := (pow_pos ht 4).trans_le regB.1
  have hratio := jointRightTotal_le_twice_left d (fun j ↦ (hd.2.2.1 j).1)
    regB hYB hc
  unfold offSpouseInterceptor
  split
  · simp only [measureReal_empty]; positivity
  next hf =>
    let q : JointOffSpouseIndex A B := ⟨ij, hf⟩
    rw [jointOffSpouse_coordinate_real d hpos q _ (measurableSet_Ioo.prod measurableSet_Ioo)]
    by_cases hx : jointManSpouseScoreRight d ij.1 ≤ jointManSpouseScoreLeft d ij.1
    · by_cases hy : jointWomanSpouseScoreLeft d ij.2 ≤ jointWomanSpouseScoreRight d ij.2
      · exact regular_cell_interception_le ht.le hN hYA hYB le_rfl hratio
          (hd.2.1 _).1 hx (hd.2.2.1 _).1 hy (hd.1 _).2.le (hd.2.2.2 _).2
          (regA.2.1 _) (regB.2.1 _) (regA.2.2 _) (regB.2.2 _) hsmall
      · simp [Set.Ioo_eq_empty_of_le (le_of_not_ge hy)]; positivity
    · simp [Set.Ioo_eq_empty_of_le (le_of_not_ge hx)]; positivity

/-- The cardinality-dependent bound of the uniform interception lemma: the candidate
cells form the Cartesian product, so independence between their events is not needed. -/
theorem jointOffSpouse_interceptor_union_card_le {n : ℕ} {A B : Matching n}
    (d : JointSpouseScores A B)
    (hpos : jointOffSpouseScoreLaw A B (jointOffSpouseNonblocking d) ≠ 0)
    (ht : 0 < logSize n) (hN : 0 < (n : ℝ))
    (regA : markRegularAt (jointManSpouseScoreLeft d) (jointWomanSpouseScoreLeft d))
    (regB : markRegularAt (jointManSpouseScoreRight d) (jointWomanSpouseScoreRight d))
    (hd : (∀ i, jointManSpouseScoreLeft d i ∈ Ico 0 1) ∧
      (∀ i, jointManSpouseScoreRight d i ∈ Ico 0 1) ∧
      (∀ j, jointWomanSpouseScoreLeft d j ∈ Icc 0 1) ∧
      (∀ j, jointWomanSpouseScoreRight d j ∈ Icc 0 1))
    (hc : ((commonMatchingLabels A B)ᶜ.card : ℝ) * (12 * logSize n / n) ≤ 1 / 2)
    (hsmall : 384 * logSize n ^ 2 / n ≤ 1 / 2) (H J : Finset (Fin n)) :
    (jointOffSpouseProbabilityLaw d).real (⋃ ij ∈ H ×ˢ J, offSpouseInterceptor d ij) ≤
      H.card * J.card * (768 * logSize n ^ 2 / n) := by
  let := jointOffSpouseProbabilityLaw_isProbabilityMeasure d hpos
  exact any_interception_le H J _ fun ij _ ↦
    jointOffSpouse_interceptor_le d hpos ht hN regA regB hd hc hsmall ij

/-- Uniform interception on actual fibers, for any two label-determined candidate sets.
The small-support rate does not condition on an exposed-cycle count. -/
theorem eventually_jointSpouse_interceptor_union_le :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (A B : Matching n),
      ((commonMatchingLabels A B)ᶜ.card : ℝ) ≤ 2 * n / logSize n ^ 6 →
      ∀ᵐ d ∂jointSpouseScoreLaw A B,
      markRegularAt (jointManSpouseScoreLeft d) (jointWomanSpouseScoreLeft d) →
      markRegularAt (jointManSpouseScoreRight d) (jointWomanSpouseScoreRight d) →
      ∀ (H J : Finset (Fin n)), (H.card : ℝ) ≤ logSize n ^ 2 →
      (J.card : ℝ) ≤ n / logSize n ^ 6 →
      jointOffSpouseProbabilityLaw d (⋃ ij ∈ H ×ˢ J, offSpouseInterceptor d ij) ≤
        ENNReal.ofReal (768 / logSize n ^ 2) := by
  open Filter in
  have hlog : Filter.Tendsto (fun n : ℕ ↦ logSize n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 384 * logSize n ^ 2 / n) Filter.atTop (nhds 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) _ _)).const_mul 384
    simpa [logSize, Function.comp_def, mul_div_assoc] using h
  filter_upwards [hlog.eventually_ge_atTop 3, (tendsto_order.mp hlim).2 (1/2) (by norm_num),
    Filter.eventually_gt_atTop (0 : ℕ)] with n ht hs hn
  intro A B hsize
  filter_upwards [ae_jointSpouse_thresholds A B] with d hd
  intro hA hB H J hH hJ
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht' : 0 < logSize n := by linarith
  have hpos := (jointOffSpouseScoreLaw_nonblocking_pos d hd.1 hd.2.1).ne'
  let := jointOffSpouseProbabilityLaw_isProbabilityMeasure d hpos
  have hc : ((commonMatchingLabels A B)ᶜ.card : ℝ) * (12 * logSize n / n) ≤ 1 / 2 := calc
    _ ≤ (2 * n / logSize n ^ 6) * (12 * logSize n / n) :=
      mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = 24 / logSize n ^ 5 := by field_simp; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (pow_pos ht' 5)).2
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) ht 5
      norm_num at hp
      linarith
  rw [← ofReal_measureReal (measure_ne_top (jointOffSpouseProbabilityLaw d) _)]
  exact ENNReal.ofReal_le_ofReal (small_support_interception_le _ H J _ ht' hN hH hJ
    (fun ij _ ↦ jointOffSpouse_interceptor_le d hpos ht' hN hA hB hd hc hs.le ij))

end StableMatchingRefutation
