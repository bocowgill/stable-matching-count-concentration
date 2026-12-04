module

public import StableMatchingRefutation.ComparableOverlap
import all StableMatchingRefutation.SingleMark.PittelSimplexMoments

/-! # A common ambient cap for the two comparable-pair angle arrays

Both simplex arrays satisfy the same ambient-coordinate bound outside an explicit
exception of mass at most `3/n`, uniformly for `n/2 ≤ m ≤ n`. -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace StableMatchingRefutation
noncomputable section

/-- The shared cap is expressed in terms of the ambient market size. -/
def comparableAngleCap (n : ℕ) : ℝ := 24 * Real.log n / n

/-- Joint coordinate bounds for both arrays, without reference to a particular embedding. -/
def comparableCapEvent (n m : ℕ) : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
  {z | (∀ i, z.1 i ≤ comparableAngleCap n) ∧ ∀ i, z.2 i ≤ comparableAngleCap n}

theorem measurableSet_comparableCapEvent (n m : ℕ) : MeasurableSet (comparableCapEvent n m) := by
  unfold comparableCapEvent
  simp only [ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const)

/-- A quantitative maximum bound for the normalized simplex array, by the
`⌈2 log n⌉`th Dirichlet monomial moment. -/
theorem spouseAngularLaw_largeCoordinate_le {n : ℕ} (hn : 0 < n) (hl : 1 ≤ Real.log n) :
    spouseAngularLaw n {w | ∃ i, 12 * Real.log n / n < w i} ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
  let k : ℕ := ⌈2 * Real.log (n : ℝ)⌉₊
  let t : ℝ := 12 * Real.log (n : ℝ) / n
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlogpos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hl
  have ht : 0 < t := by dsimp [t]; positivity
  have hklo : 2 * Real.log (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hkhi : (k : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log (n : ℝ) by positivity)
    change (k : ℝ) < 2 * Real.log (n : ℝ) + 1 at h
    linarith
  have hratio : (k : ℝ) / n / t ≤ 4⁻¹ := by
    dsimp only [t]
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity : 0 < 12 * Real.log (n : ℝ))]
    rw [div_mul_cancel₀ _ hnR.ne']
    linarith
  have hpow : ((k : ℝ) / n / t) ^ k ≤ ((n : ℝ) ^ 2)⁻¹ := by
    calc
      _ ≤ (4⁻¹ : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hratio _
      _ ≤ Real.exp (-1) ^ k := by
        apply pow_le_pow_left₀ (by norm_num)
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by norm_num))
      _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hklo)
      _ = _ := by
        rw [Real.exp_neg, ← Nat.cast_two (R := ℝ), Real.exp_nat_mul, Real.exp_log hnR]
  calc
    _ ≤ ∑ i : Fin n, spouseAngularLaw n {w | t < w i} := by
      rw [ofPred_exists]
      exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin n, ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹) :=
      Finset.sum_le_sum fun i _ ↦ (measure_angle_large_coordinate_of_power hn i k ht
        (lintegral_angle_power_of_monomial _ (lintegral_spouseAngularLaw_monomial hn) i k)).trans (ENNReal.ofReal_le_ofReal hpow)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

/-- Coordinate-cap exception of simultaneous ambient size for arbitrary moved sets
occupying at least half the labels. -/
theorem comparableCapEvent_compl_le {n m : ℕ} (hm₃ : 3 ≤ m) (hmn : m ≤ n) (hnm : n ≤ 2*m) :
    ((spouseAngularLaw n).prod (spouseAngularLaw m)).real (comparableCapEvent n m)ᶜ ≤
      3 / n := by
  have hlog {d : ℕ} (hd : 3 ≤ d) : 1 ≤ Real.log d :=
    (Real.le_log_iff_exp_le (by positivity)).mpr
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hd))
  have hm0 : 0 < (m : ℝ) := by positivity
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : (n : ℝ) ≤ 2*m := by exact_mod_cast hnm
  have hln : 0 ≤ Real.log n := (by norm_num : (0 : ℝ) ≤ 1).trans (hlog (hm₃.trans hmn))
  have hlm : Real.log m ≤ Real.log n := Real.log_le_log hm0 (by exact_mod_cast hmn)
  have h1 : 12 * Real.log n / n ≤ comparableAngleCap n := by
    apply div_le_div_of_nonneg_right _ hn0.le
    linarith
  have h2 : 12 * Real.log m / m ≤ comparableAngleCap n := by
    calc
      _ ≤ 12 * Real.log n / m :=
        div_le_div_of_nonneg_right (by linarith only [hlm]) hm0.le
      _ ≤ _ := (div_le_div_iff₀ hm0 hn0).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hm' hln])
  let B (d : ℕ) : Set (Fin d → ℝ) := {w | ∃ i, 12 * Real.log d / d < w i}
  have hB (d : ℕ) (hd : 3 ≤ d) : (spouseAngularLaw d).real (B d) ≤ (d : ℝ)⁻¹ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      (spouseAngularLaw_largeCoordinate_le (by omega) (hlog hd))
  have hsub : (comparableCapEvent n m)ᶜ ⊆
      (B n ×ˢ (univ : Set (Fin m → ℝ))) ∪ (univ ×ˢ B m) := by
    intro z hz
    by_contra! hg
    apply hz
    refine ⟨fun i ↦ le_of_not_gt fun hi ↦ ?_, fun i ↦ le_of_not_gt fun hi ↦ ?_⟩
    · exact hg (Or.inl ⟨⟨i, h1.trans_lt hi⟩, mem_univ _⟩)
    · exact hg (Or.inr ⟨mem_univ _, ⟨i, h2.trans_lt hi⟩⟩)
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ = (spouseAngularLaw n).real (B n) + (spouseAngularLaw m).real (B m) := by simp
    _ ≤ (n : ℝ)⁻¹ + (m : ℝ)⁻¹ := add_le_add (hB n (hm₃.trans hmn)) (hB m hm₃)
    _ ≤ 3 / n := by
      have hh : (1 : ℝ) / m ≤ 2/n := (div_le_div_iff₀ hm0 hn0).mpr (by linarith)
      rw [← one_div, ← one_div (m : ℝ)]
      calc
        (1 : ℝ)/n + 1/m ≤ (1 : ℝ)/n + 2/n := add_le_add_right hh _
        _ = (3 : ℝ)/n := by ring

/-- Two deleted labels remove at most twice the common ambient coordinate cap. -/
theorem sum_compl_ge_of_comparableCap {d n : ℕ} (w : Fin d → ℝ) (hw : ∑ i, w i = 1)
    (hcap : ∀ i, w i ≤ comparableAngleCap n) (s : Finset (Fin d)) (hs : s.card ≤ 2)
    (hc : 0 ≤ comparableAngleCap n) :
    1 - 2 * comparableAngleCap n ≤ ∑ i ∈ sᶜ, w i := by
  have h := s.sum_add_sum_compl w
  rw [hw] at h
  have hs' : (∑ i ∈ s, w i) ≤ (s.card : ℝ) * comparableAngleCap n := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := s) (fun i _ ↦ hcap i)
  have hh := mul_le_mul_of_nonneg_right (show (s.card : ℝ) ≤ 2 by exact_mod_cast hs) hc
  linarith only [h, hs', hh]

theorem tendsto_comparableAngleCap : Tendsto comparableAngleCap atTop (𝓝 0) := by
  unfold comparableAngleCap
  simpa only [id_eq, mul_div_assoc, mul_zero, Function.comp_def] using
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (24 : ℝ)

/-- The two ambient coordinate caps and all three normalized quadratic estimates hold
on this single set. Its mixed statistic allows an arbitrary reindexing of the moved labels. -/
def comparableAngularBulk {n m : ℕ} (e : Fin m ↪ Fin n) (η : ℝ) :
    Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
  {z | z ∈ comparableCapEvent n m ∧ |pittelAngularSquareScore z.1 - 2| ≤ η ∧
    |pittelAngularSquareScore z.2 - 2| ≤ η ∧ |comparableAngularOverlap e z - 1| ≤ η}

theorem measurableSet_comparableAngularBulk {n m : ℕ} (e : Fin m ↪ Fin n) (η : ℝ) :
    MeasurableSet (comparableAngularBulk e η) := by
  unfold comparableAngularBulk
  simp only [ofPred_and]
  unfold pittelAngularSquareScore comparableAngularOverlap
  exact (measurableSet_comparableCapEvent n m).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const)))

/-- An explicit finite-size bound for the entire bulk exception. In particular the
bound is uniform in the moved set, even for a tolerance that varies with n. -/
theorem comparableAngularBulk_compl_le {n m : ℕ} (hm₃ : 3 ≤ m) (hnm : n ≤ 2*m)
    (e : Fin m ↪ Fin n) {η : ℝ} (hη : 0 < η) :
    ((spouseAngularLaw n).prod (spouseAngularLaw m)).real (comparableAngularBulk e η)ᶜ ≤
      (3 + 88 / η^2) / n := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding e
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm' : (n : ℝ) ≤ 2*m := by exact_mod_cast hnm
  let S (d : ℕ) : Set (Fin d → ℝ) := {w | η < |pittelAngularSquareScore w - 2|}
  have hS (d : ℕ) (hd : 0 < d) : (spouseAngularLaw d).real (S d) ≤ 28 / (η^2 * d) := by
    have hsupp : ∀ᵐ w ∂spouseAngularLaw d, ∀ i, w i ∈ Icc (0 : ℝ) 1 :=
      (ae_spouseAngularLaw hd).mono fun w hw i ↦
        ⟨hw.1 i, hw.2 ▸ Finset.single_le_sum (f := w) (fun j _ ↦ hw.1 j) (Finset.mem_univ i)⟩
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (pittel_angular_measure_deviation_le hsupp (integral_spouseAngularLaw_monomial hd) hd hη)
  let O := {z | η ≤ |comparableAngularOverlap e z - 1|}
  let P := (spouseAngularLaw n).prod (spouseAngularLaw m)
  have hsub : (comparableAngularBulk e η)ᶜ ⊆ ((comparableCapEvent n m)ᶜ ∪
      (S n ×ˢ univ)) ∪ ((univ ×ˢ S m) ∪ O) := by
    intro z hz
    by_contra! hg
    apply hz
    refine ⟨of_not_not fun h ↦ hg (Or.inl (Or.inl h)),
      le_of_not_gt fun h ↦ hg (Or.inl (Or.inr ⟨h, mem_univ _⟩)),
      le_of_not_gt fun h ↦ hg (Or.inr (Or.inl ⟨mem_univ _, h⟩)),
      le_of_not_gt fun h ↦ hg (Or.inr (Or.inr h.le))⟩
  have hq : 28/(η^2*m) ≤ 56/(η^2*n) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hm' (sq_nonneg η)]
  have ho : 2/(((m : ℝ)+1)*η^2) ≤ 4/(η^2*n) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hm' (sq_nonneg η), sq_nonneg η]
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := (measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ = (P.real (comparableCapEvent n m)ᶜ + (spouseAngularLaw n).real (S n)) +
        ((spouseAngularLaw m).real (S m) + P.real O) := by simp [P]
    _ ≤ (3/n + 28/(η^2*n)) + (56/(η^2*n) + 4/(η^2*n)) :=
      add_le_add (add_le_add (comparableCapEvent_compl_le hm₃ hmn hnm) (hS n (by omega)))
        (add_le_add ((hS m (by omega)).trans hq)
          ((comparableAngularOverlap_deviation_le (by omega) e hη).trans ho))
    _ = _ := by ring

/-- For every near-full sequence of moved sets the concrete joint bulk exception vanishes. -/
theorem tendsto_comparableAngularBulk_compl_zero {m : ℕ → ℕ}
    (hnear : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 1))
    (e : ∀ n, Fin (m n) ↪ Fin n) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n ↦ ((spouseAngularLaw n).prod (spouseAngularLaw (m n))).real
      (comparableAngularBulk (e n) η)ᶜ) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) _
    (tendsto_const_div_atTop_nhds_zero_nat (3 + 88/η^2))
  filter_upwards [eventually_ge_atTop (6 : ℕ),
    hnear.eventually_const_le (show (1/2 : ℝ) < 1 by norm_num)] with n hn hr
  have hnr : 0 < (n : ℝ) := by positivity
  have hhalf := (le_div_iff₀ hnr).mp hr
  have hl : n ≤ 2 * m n := by
    exact_mod_cast (show (n : ℝ) ≤ 2*(m n : ℝ) by linarith only [hhalf])
  exact comparableAngularBulk_compl_le (by omega) hl (e n) hη

end
end StableMatchingRefutation
