module

public import StableMatchingRefutation.SingleMark.PittelSimplexMoments

/-! # Overlap of the two simplex directions in a comparable pair

Craig Lennon, *On the Likely Number of Stable Marriages* (2007), §5.2, p. 108:
the mixed quadratic term in (5.2.17) uses two independent uniform partitions.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace StableMatchingRefutation

noncomputable section

private theorem coord_mono_single {n : ℕ} (w : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    (∏ j, w j ^ Pi.single i k j) = w i ^ k := by
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim), Pi.single_eq_same]

private theorem fac_mono_single {n : ℕ} (i : Fin n) (k : ℕ) :
    (∏ j, (Nat.factorial ((Pi.single i k : Fin n → ℕ) j) : ℝ)) = k.factorial := by
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim), Pi.single_eq_same]

private theorem angular_integral_pow {n : ℕ} (i : Fin n) (k : ℕ) :
    (∫ w, w i ^ k ∂spouseAngularLaw n) =
      (k.factorial : ℝ) * (n - 1).factorial / (n - 1 + k).factorial := by
  simpa [coord_mono_single, fac_mono_single, Finset.sum_pi_single'] using
    integral_spouseAngularLaw_monomial (Nat.zero_lt_of_lt i.isLt) (Pi.single i k)

private theorem angular_integral_coord {n : ℕ} (i : Fin n) :
    (∫ w, w i ∂spouseAngularLaw n) = 1 / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt i.isLt)
  have h := angular_integral_pow i 1
  simp [Nat.factorial_succ] at h
  rw [h, Nat.cast_succ]
  field_simp [Nat.factorial_ne_zero]

private theorem angular_integral_pair {n : ℕ} (i j : Fin n) :
    (∫ w, w i * w j ∂spouseAngularLaw n) =
      (if i = j then 2 else 1) / ((n : ℝ) * (n + 1)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hf : (0 : ℝ) < (n - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : ((n - 1 + 2).factorial : ℝ) = (n - 1).factorial * n * ((n : ℝ) + 1) := by
    rw [show n - 1 + 2 = (n - 1 + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      show n - 1 + 1 = n by omega]
    push_cast
    ring
  by_cases hij : i = j
  · subst j
    simp_rw [← pow_two]
    rw [ite_true, angular_integral_pow, hfac]
    norm_num
    field_simp
  · have h := integral_spouseAngularLaw_monomial hn (Pi.single i 1 + Pi.single j 1)
    have hx (l : Fin n) :
        Nat.factorial ((Pi.single i 1 + Pi.single j 1 : Fin n → ℕ) l) = 1 := by
      by_cases hli : l = i
      · subst l
        simp [Pi.single_eq_of_ne hij]
      · by_cases hlj : l = j
        · subst l
          simp [Pi.single_eq_of_ne hli]
        · simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
    simp only [hx, Nat.cast_one, Finset.prod_const_one] at h
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, coord_mono_single, pow_one,
      Finset.sum_add_distrib, Finset.sum_pi_single', one_mul, Finset.mem_univ, ite_true] at h
    rw [ite_eq_right hij, h, hfac]
    field_simp

private theorem ae_coord_unit {n : ℕ} (i : Fin n) :
    ∀ᵐ w ∂spouseAngularLaw n, w i ∈ Icc (0 : ℝ) 1 :=
  (ae_spouseAngularLaw (Nat.zero_lt_of_lt i.isLt)).mono fun w hw ↦
    ⟨hw.1 i, hw.2 ▸ Finset.single_le_sum (f := w) (fun j _ ↦ hw.1 j) (Finset.mem_univ i)⟩

private theorem integrable_coord {n : ℕ} (i : Fin n) :
    Integrable (fun w ↦ w i) (spouseAngularLaw n) :=
  Integrable.of_bound (continuous_apply i).aestronglyMeasurable 1 ((ae_coord_unit i).mono fun _ hi ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hi.1] using hi.2)

private theorem integrable_coord_pair {n : ℕ} (i j : Fin n) :
    Integrable (fun w ↦ w i * w j) (spouseAngularLaw n) := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [ae_coord_unit i, ae_coord_unit j] with w hi hj
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi.1 hj.1)]
  exact (mul_le_of_le_one_left hj.1 hi.2).trans hj.2

/-- The normalized mixed quadratic term for two angular partitions. The embedding selects the
coordinates of the first partition indexed by the moved partners. -/
def comparableAngularOverlap {n m : ℕ} (e : Fin m ↪ Fin n)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ := n * ∑ i, z.1 (e i) * z.2 i

private theorem integrable_overlap {n m : ℕ} (e : Fin m ↪ Fin n) :
    Integrable (comparableAngularOverlap e) ((spouseAngularLaw n).prod (spouseAngularLaw m)) :=
  (integrable_finsetSum _ fun i _ ↦ (integrable_coord (e i)).mul_prod (integrable_coord i)).const_mul _

/-- Independent uniform simplex coordinates give normalized overlap of mean exactly one. -/
theorem integral_comparableAngularOverlap {n m : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin n) :
    (∫ z, comparableAngularOverlap e z ∂(spouseAngularLaw n).prod (spouseAngularLaw m)) = 1 := by
  have hn := Nat.zero_lt_of_lt (e ⟨0, hm⟩).isLt
  simp only [comparableAngularOverlap]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦
    (integrable_coord (e i)).mul_prod (integrable_coord i))]
  have hprod (i : Fin m) := integral_prod_mul (μ := spouseAngularLaw n) (ν := spouseAngularLaw m)
    (fun w ↦ w (e i)) (fun w ↦ w i)
  simp_rw [hprod, angular_integral_coord]
  simp [nsmul_eq_mul, field]

private theorem overlap_square {n m : ℕ} (e : Fin m ↪ Fin n)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    comparableAngularOverlap e z ^ 2 = (n : ℝ) ^ 2 *
      ∑ i, ∑ j, (z.1 (e i) * z.1 (e j)) * (z.2 i * z.2 j) := by
  simp_rw [comparableAngularOverlap, mul_pow, sq (∑ _ : Fin m, _), Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem integrable_overlap_sq {n m : ℕ} (e : Fin m ↪ Fin n) :
    Integrable (fun z ↦ comparableAngularOverlap e z ^ 2)
      ((spouseAngularLaw n).prod (spouseAngularLaw m)) := by
  simp_rw [overlap_square]
  exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_coord_pair (e i) (e j)).mul_prod (integrable_coord_pair i j)).const_mul _

/-- The mixed second moment includes the diagonal and off-diagonal coordinate contributions. -/
theorem integral_comparableAngularOverlap_sq {n m : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin n) :
    (∫ z, comparableAngularOverlap e z ^ 2 ∂(spouseAngularLaw n).prod (spouseAngularLaw m)) =
      (n : ℝ) * (m + 3) / ((n + 1) * (m + 1)) := by
  have hn := Nat.zero_lt_of_lt (e ⟨0, hm⟩).isLt
  simp_rw [overlap_square]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_coord_pair (e i) (e j)).mul_prod (integrable_coord_pair i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦
    (integrable_coord_pair _ (e j)).mul_prod (integrable_coord_pair _ j))]
  have hprod (i j : Fin m) := integral_prod_mul (μ := spouseAngularLaw n) (ν := spouseAngularLaw m)
    (fun w ↦ w (e i) * w (e j)) (fun w ↦ w i * w j)
  simp_rw [hprod, angular_integral_pair,
    e.injective.eq_iff]
  have hterm (i j : Fin m) : (if i = j then 2 else 1) / ((n : ℝ) * (n + 1)) *
      ((if i = j then 2 else 1) / ((m : ℝ) * (m + 1))) =
      ((if i = j then (3 : ℝ) else 0) + 1) / ((n * (n + 1)) * (m * (m + 1) : ℝ)) := by
    rw [div_mul_div_comm]
    split_ifs <;> norm_num
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  simp [nsmul_eq_mul]
  field_simp [Nat.ne_of_gt hm, Nat.ne_of_gt hn]
  ring

private theorem overlap_centered_sq {n m : ℕ} (e : Fin m ↪ Fin n) :
    (fun z ↦ (comparableAngularOverlap e z - 1)^2) =
      fun z ↦ comparableAngularOverlap e z ^ 2 - 2 * comparableAngularOverlap e z + 1 := by
  funext z
  ring

/-- The centered mixed statistic has variance at most twice the inverse moved-set size. -/
theorem comparableAngularOverlap_variance_le {n m : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin n) :
    (∫ z, (comparableAngularOverlap e z - 1)^2 ∂(spouseAngularLaw n).prod (spouseAngularLaw m)) ≤
      2 / ((m : ℝ) + 1) := by
  have hlin := (integrable_overlap e).const_mul (2 : ℝ)
  have hsub : Integrable (fun z ↦ comparableAngularOverlap e z ^ 2 - 2 * comparableAngularOverlap e z)
      ((spouseAngularLaw n).prod (spouseAngularLaw m)) := (integrable_overlap_sq e).sub hlin
  rw [overlap_centered_sq, integral_add hsub (integrable_const (1 : ℝ)),
    integral_sub (integrable_overlap_sq e) hlin, integral_const_mul, integral_const,
    integral_comparableAngularOverlap_sq hm, integral_comparableAngularOverlap hm]
  simp only [probReal_univ, one_smul]
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have hq : 0 < (n : ℝ) + 1 := by positivity
  field_simp
  nlinarith

/-- Uniform Chebyshev bound for Lennon's mixed-coordinate term, including arbitrary relabeling. -/
theorem comparableAngularOverlap_deviation_le {n m : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin n)
    {ε : ℝ} (hε : 0 < ε) :
    ((spouseAngularLaw n).prod (spouseAngularLaw m)).real
        {z | ε ≤ |comparableAngularOverlap e z - 1|} ≤ 2 / ((m + 1) * ε ^ 2) := by
  have hi : Integrable (fun z ↦ (comparableAngularOverlap e z - 1)^2)
      ((spouseAngularLaw n).prod (spouseAngularLaw m)) := by
    rw [overlap_centered_sq]
    exact ((integrable_overlap_sq e).sub ((integrable_overlap e).const_mul _)).add (integrable_const _)
  have h := (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (fun z ↦ sq_nonneg _))
    hi (ε ^ 2)).trans (comparableAngularOverlap_variance_le hm e)
  have heq : {z | ε ^ 2 ≤ (comparableAngularOverlap e z - 1)^2} =
      {z | ε ≤ |comparableAngularOverlap e z - 1|} := by
    ext z
    change ε ^ 2 ≤ (comparableAngularOverlap e z - 1)^2 ↔ _
    rw [sq_le_sq, abs_of_pos hε]
    rfl
  rw [heq] at h
  rw [← div_div, le_div_iff₀ (sq_pos_of_pos hε)]
  linarith

/-- The mixed coordinate in (5.2.17) converges to one in probability. Only the smaller
dimension must grow; the choice of embedded coordinates may vary with market size. -/
theorem tendsto_comparableAngularOverlap_deviation {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (e : ∀ n, Fin (m n) ↪ Fin n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ((spouseAngularLaw n).prod (spouseAngularLaw (m n))).real
      {z | ε ≤ |comparableAngularOverlap (e n) z - 1|}) atTop (𝓝 0) := by
  have ht : Tendsto (fun n ↦ (m n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hm).atTop_add tendsto_const_nhds
  have hr : Tendsto (fun n ↦ 2 / (((m n : ℝ) + 1) * ε ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ht.atTop_mul_const (sq_pos_of_pos hε))
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    _ hr
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  exact comparableAngularOverlap_deviation_le hn (e n) hε

end

end StableMatchingRefutation
