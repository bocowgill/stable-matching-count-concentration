module

public import StableMatchingRefutation.Marking
public import StableMatchingRefutation.SingleMark.Cells

/-! # An upper bound for the probability of a successor arc

Score and cycle arguments adapted from the private LennonPittel development at 74c5030b. -/

@[expose] public section
open Function Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped Topology BigOperators ENNReal
namespace StableMatchingRefutation
private theorem inv_one_sub_mul_le {a b : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha : a ≤ 1 / 2) (hb : b ≤ 1 / 2) :
    (1 - a)⁻¹ * (1 - b)⁻¹ ≤ 1 + 4 * (a + b) := by
  have hinv (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ≤ 1 / 2) : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - x)]
    nlinarith [mul_nonneg hx₀ (show 0 ≤ 1 - 2 * x by linarith)]
  calc
    _ ≤ (1 + 2 * a) * (1 + 2 * b) :=
      mul_le_mul (hinv a ha₀ ha) (hinv b hb₀ hb)
        (inv_nonneg.mpr (by linarith)) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg hb₀ (show 0 ≤ 2 - 4 * a by linarith)]

/-- An explicit multiplier slack absorbing the two denominator corrections
in the good-score successor bound. -/
noncomputable def coexposureSuccessorPerturbation (n : ℕ) : ℝ :=
  1000 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ)

/-- Eventually both score denominators are positive and the resulting
perturbation is small enough for the Gaussian-scale cutoff. -/
theorem eventually_coexposureSuccessorPerturbation_bounds :
    ∀ᶠ n : ℕ in atTop,
      0 < n ∧
      0 ≤ coexposureSuccessorPerturbation n ∧
      coexposureSuccessorPerturbation n ≤ 1 / Real.sqrt (n : ℝ) ∧
      0 < 1 - 192 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ∧
      0 < 1 - 24 * Real.log (n : ℝ) / (n : ℝ) ∧
      (1 - 192 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ))⁻¹ *
        (1 - 24 * Real.log (n : ℝ) / (n : ℝ))⁻¹ ≤
          1 + coexposureSuccessorPerturbation n := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  have hbound := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show 0 < (1 / 2 : ℝ) by norm_num)).comp_tendsto hcast).bound
      (show 0 < (1 / 1000 : ℝ) by norm_num)
  filter_upwards [hlog, hbound, eventually_ge_atTop (4 : ℕ)] with n hlogn hnorm hn4
  let x := (n : ℝ)
  let l := Real.log x
  let s := Real.sqrt x
  have hn : 0 < n := by omega
  have hx : 0 < x := by positivity
  have hl : 1 ≤ l := hlogn
  have hs₂ : s ^ 2 = x := Real.sq_sqrt hx.le
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hs_ge : 2 ≤ s := by
    change 2 ≤ Real.sqrt x
    have h := Real.sqrt_le_sqrt (show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4)
    rwa [show Real.sqrt (4 : ℝ) = 2 by norm_num] at h
  have hnorm' : l ^ 2 ≤ (1 / 1000 : ℝ) * s := by
    change ‖l ^ (2 : ℝ)‖ ≤ (1 / 1000 : ℝ) * ‖x ^ (1 / 2 : ℝ)‖ at hnorm
    rw [← Real.sqrt_eq_rpow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg hs.le] at hnorm
    exact hnorm
  let d := coexposureSuccessorPerturbation n
  have hd : d = 1000 * l ^ 2 / x := rfl
  have hd₀ : 0 ≤ d := by rw [hd]; positivity
  have hd_s : d ≤ 1 / s := by
    calc
      d ≤ s / x := by rw [hd]; exact div_le_div_of_nonneg_right (by linarith) hx.le
      _ = s / s ^ 2 := by rw [hs₂]
      _ = 1 / s := by field_simp
  have hd_half : d ≤ 1 / 2 :=
    hd_s.trans (one_div_le_one_div_of_le (by norm_num) hs_ge)
  let a := 192 * l ^ 2 / x
  let b := 24 * l / x
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hsum : 4 * (a + b) ≤ d := by
    rw [hd]
    dsimp [a, b]
    rw [← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx.le
    nlinarith [mul_nonneg (show 0 ≤ l - 1 by linarith) (show 0 ≤ l by linarith)]
  have ha : a ≤ 1 / 2 := (show a ≤ 4 * (a + b) by linarith).trans (hsum.trans hd_half)
  have hb : b ≤ 1 / 2 := (show b ≤ 4 * (a + b) by linarith).trans (hsum.trans hd_half)
  exact ⟨hn, hd₀, hd_s, by change 0 < 1 - a; linarith, by change 0 < 1 - b; linarith,
    (inv_one_sub_mul_le ha₀ hb₀ ha hb).trans (add_le_add_right hsum _)⟩
/-- The male spouse score at a diagonal entry. -/
def diagonalMale {n : ℕ} (d : DiagonalScorePairs n) (i : Fin n) : ℝ :=
  (diagonalPairAt d i).1

/-- The female spouse score at a diagonal entry. -/
def diagonalFemale {n : ℕ} (d : DiagonalScorePairs n) (i : Fin n) : ℝ :=
  (diagonalPairAt d i).2

/-- The sum of the female spouse scores. -/
def diagonalFemaleTotal {n : ℕ} (d : DiagonalScorePairs n) : ℝ :=
  ∑ j, diagonalFemale d j

/-- The spouse-score cutoffs expressed on diagonal data indexed by husbands. -/
def goodDiagonalScores (n : ℕ) : Set (DiagonalScorePairs n) :=
  {d | 2 ≤ diagonalFemaleTotal d ∧
    (∀ j, diagonalFemale d j / diagonalFemaleTotal d ≤ 12 * Real.log n / n) ∧
    (∀ i, diagonalMale d i ≤ 8 * Real.log n / (diagonalFemaleTotal d - 1))}

/-- Reindexing by husbands preserves each of the three spouse cutoffs. -/
theorem mem_goodDiagonalScores_iff {n : ℕ} (x : ScoreProfile n) (μ : Matching n) :
    (splitScorePairs μ x).1 ∈ goodDiagonalScores n ↔ GoodSpouseScores x μ := by
  have hy (j : Fin n) : diagonalFemale (splitScorePairs μ x).1 j =
      femaleSpouseScore x μ (μ j) := by
    simp [diagonalFemale, diagonalPairAt_splitScorePairs, femaleSpouseScore]
  have hs : diagonalFemaleTotal (splitScorePairs μ x).1 = femaleSpouseTotal x μ := by
    simp only [diagonalFemaleTotal, hy, femaleSpouseTotal]
    exact Equiv.sum_comp μ (fun j ↦ x (.inr j) (μ.symm j))
  have hall : (∀ j, femaleSpouseScore x μ (μ j) / femaleSpouseTotal x μ ≤
      12 * Real.log n / n) ↔
      ∀ j, femaleSpouseScore x μ j / femaleSpouseTotal x μ ≤ 12 * Real.log n / n :=
    ⟨fun h j ↦ by simpa only [Equiv.apply_symm_apply] using h (μ.symm j),
      fun h j ↦ h (μ j)⟩
  simp only [goodDiagonalScores, mem_ofPred_eq, GoodSpouseScores, hs, hy, diagonalMale,
    diagonalPairAt_splitScorePairs, maleSpouseScore, hall]

/-- The diagonal score cutoffs are measurable. -/
theorem measurableSet_goodDiagonalScores (n : ℕ) : MeasurableSet (goodDiagonalScores n) := by
  have hm (i : Fin n) : Measurable (fun d : DiagonalScorePairs n ↦ diagonalMale d i) :=
    measurable_fst.comp (measurable_pi_apply _)
  have hf (i : Fin n) : Measurable (fun d : DiagonalScorePairs n ↦ diagonalFemale d i) :=
    measurable_snd.comp (measurable_pi_apply _)
  have hs : Measurable (fun d : DiagonalScorePairs n ↦ diagonalFemaleTotal d) :=
    Finset.measurable_sum _ fun i _ ↦ hf i
  unfold goodDiagonalScores
  simp only [ofPred_and, ofPred_forall]
  exact (measurableSet_le measurable_const hs).inter
    ((MeasurableSet.iInter fun j ↦ measurableSet_le ((hf j).div hs) measurable_const).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_le (hm i)
        (measurable_const.div (hs.sub measurable_const))))

private theorem diagonal_good_product_le {n : ℕ} {d : DiagonalScorePairs n}
    (hg : d ∈ goodDiagonalScores n) (hx : ∀ i, 0 ≤ diagonalMale d i)
    (hy : ∀ j, 0 ≤ diagonalFemale d j) (i j : Fin n) :
    diagonalMale d i * diagonalFemale d j ≤ 192 * (Real.log n) ^ 2 / n := by
  let s := diagonalFemaleTotal d
  have hs : 2 ≤ s := hg.1
  have hspos : 0 < s := by linarith
  have hsone : 0 < s - 1 := by linarith
  have hscale : s / (s - 1) ≤ 2 := (div_le_iff₀ hsone).2 (by linarith)
  calc
    diagonalMale d i * diagonalFemale d j =
        (diagonalMale d i * (diagonalFemale d j / s)) * s := by
          rw [mul_assoc, div_mul_cancel₀ _ hspos.ne']
    _ ≤ (8 * Real.log n / (s - 1) * (12 * Real.log n / n)) * s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hg.2.2 i) (hg.2.1 j) (div_nonneg (hy j) hspos.le)
          ((hx i).trans (hg.2.2 i))) hspos.le
    _ = (96 * (Real.log n) ^ 2 / n) * (s / (s - 1)) := by ring
    _ ≤ (96 * (Real.log n) ^ 2 / n) * 2 := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

private theorem diagonal_competitor_sum {n : ℕ} (y : Fin n → ℝ)
    (i : Fin n) (j : {j : Fin n // i ≠ j}) :
    (∑ k : {k : {k : Fin n // i ≠ k} // k ≠ j}, y k.val.val) =
      (∑ k, y k) - y i - y j.val := by
  classical
  have houter : (∑ k : {k : Fin n // i ≠ k}, y k.val) = (∑ k, y k) - y i := by
    rw [← Finset.sum_subtype (Finset.univ.erase i) (by simp [ne_comm]) y]
    linarith [Finset.sum_erase_add Finset.univ y (Finset.mem_univ i)]
  let f := fun k : {k : Fin n // i ≠ k} ↦ y k.val
  change (∑ k : {k : {k : Fin n // i ≠ k} // k ≠ j}, f k.val) =
    (∑ k, y k) - y i - f j
  rw [← Finset.sum_subtype (Finset.univ.erase j) (by simp) f]
  linarith [Finset.sum_erase_add Finset.univ f (Finset.mem_univ j)]

private theorem diagonal_arc_bound {n : ℕ} {d : DiagonalScorePairs n}
    (hg : d ∈ goodDiagonalScores n) (hx : ∀ i, 0 ≤ diagonalMale d i)
    (hy : ∀ j, 0 ≤ diagonalFemale d j)
    (hA : 0 < 1 - 192 * (Real.log n) ^ 2 / n)
    (hB : 0 < 1 - 24 * Real.log n / n)
    (hδ : (1 - 192 * (Real.log n) ^ 2 / n)⁻¹ * (1 - 24 * Real.log n / n)⁻¹ ≤
      1 + coexposureSuccessorPerturbation n) (i j : Fin n) :
    0 < diagonalFemaleTotal d - diagonalFemale d i - diagonalFemale d j ∧
      diagonalFemale d j / ((1 - diagonalMale d i * diagonalFemale d j) *
        (diagonalFemaleTotal d - diagonalFemale d i - diagonalFemale d j)) ≤
      (1 + coexposureSuccessorPerturbation n) * (diagonalFemale d j / diagonalFemaleTotal d) := by
  let s := diagonalFemaleTotal d
  let v := diagonalFemale d j
  let a := 1 - diagonalMale d i * v
  let b := s - diagonalFemale d i - v
  have hs : 0 < s := by linarith [show 2 ≤ s from hg.1]
  have ha : 1 - 192 * (Real.log n) ^ 2 / n ≤ a := by
    linarith only [diagonal_good_product_le hg hx hy i j]
  have hapos := hA.trans_le ha
  have hb : 1 - 24 * Real.log n / n ≤ b / s := by
    dsimp only [b, v]
    rw [sub_div, sub_div, div_self hs.ne']
    have hi := hg.2.1 i
    have hj := hg.2.1 j
    change diagonalFemale d i / s ≤ 12 * Real.log n / n at hi
    change diagonalFemale d j / s ≤ 12 * Real.log n / n at hj
    linarith only [hi, hj, show (24 : ℝ) * Real.log n / n =
      12 * Real.log n / n + 12 * Real.log n / n by ring]
  have hbpos : 0 < b := (div_pos_iff_of_pos_right hs).mp (hB.trans_le hb)
  refine ⟨hbpos, ?_⟩
  change v / (a * b) ≤ (1 + coexposureSuccessorPerturbation n) * (v / s)
  calc
    _ = (a⁻¹ * (b / s)⁻¹) * (v / s) := by
      field_simp [hapos.ne', hbpos.ne', hs.ne']
    _ ≤ ((1 - 192 * (Real.log n) ^ 2 / n)⁻¹ * (1 - 24 * Real.log n / n)⁻¹) * (v / s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (inv_anti₀ hA ha) (inv_anti₀ hB hb)
          (inv_nonneg.mpr (div_nonneg hbpos.le hs.le)) (inv_nonneg.mpr hA.le))
        (div_nonneg (hy j) hs.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ (div_nonneg (hy j) hs.le)

/-- The good diagonal bounds each arc by its female share times the
forward perturbation, with the unnormalized row mass kept explicit. -/
theorem stableScoreRowLaw_successor_le_of_goodDiagonalScores {n : ℕ} {d : DiagonalScorePairs n}
    (hg : d ∈ goodDiagonalScores n)
    (hx : ∀ i, (diagonalPairAt d i).1 ∈ Ico 0 1)
    (hy : ∀ j, (diagonalPairAt d j).2 ∈ Icc 0 1)
    (hA : 0 < 1 - 192 * (Real.log n) ^ 2 / n)
    (hB : 0 < 1 - 24 * Real.log n / n)
    (hδ : (1 - 192 * (Real.log n) ^ 2 / n)⁻¹ * (1 - 24 * Real.log n / n)⁻¹ ≤
      1 + coexposureSuccessorPerturbation n) (i : Fin n) (j : {j : Fin n // i ≠ j}) :
    stableScoreRowLaw d i (scoreRowSuccessorEvent d i j) ≤ stableScoreRowLaw d i univ *
      ENNReal.ofReal ((1 + coexposureSuccessorPerturbation n) *
        ((diagonalPairAt d j.val).2 / ∑ k, (diagonalPairAt d k).2)) := by
  have hsum := diagonal_competitor_sum (diagonalFemale d) i j
  have harc := diagonal_arc_bound hg (fun k ↦ (hx k).1) (fun k ↦ (hy k).1) hA hB hδ i j.val
  have hsum_pos : 0 < ∑ k : {k : {k : Fin n // i ≠ k} // k ≠ j},
      (diagonalPairAt d k.val.val).2 := by
    change 0 < ∑ k : {k : {k : Fin n // i ≠ k} // k ≠ j}, diagonalFemale d k.val.val
    rw [hsum]
    exact harc.1
  refine (stableScoreRowLaw_successor_le d i j (hx i) hy hsum_pos).trans ?_
  gcongr
  change diagonalFemale d j.val / ((1 - diagonalMale d i * diagonalFemale d j.val) *
    (∑ k : {k : {k : Fin n // i ≠ k} // k ≠ j}, diagonalFemale d k.val.val)) ≤ _
  rw [hsum]
  exact harc.2

theorem ae_diagonalMale_mem_Ico (n : ℕ) :
    ∀ᵐ d ∂diagonalScoreLaw n, ∀ i, diagonalMale d i ∈ Ico (0 : ℝ) 1 := by
  have hne : ∀ᵐ t ∂unitScoreLaw, t ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  have hu : ∀ᵐ t ∂unitScoreLaw, t ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc :
      MeasurableSet (Icc (0 : ℝ) 1)), hne] with t ht hne
    exact ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  have hp : ∀ᵐ z ∂unitScorePairLaw, z.1 ∈ Ico (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := unitScoreLaw)
      (ν := unitScoreLaw)).ae hu
  exact ae_all_iff.2 fun i ↦ (Measure.tendsto_eval_ae_ae
    (μ := fun _ : {q : ScorePairIndex n // q.1 = q.2} ↦ unitScorePairLaw)
    (i := ⟨(i,i), rfl⟩)).eventually hp
end StableMatchingRefutation
