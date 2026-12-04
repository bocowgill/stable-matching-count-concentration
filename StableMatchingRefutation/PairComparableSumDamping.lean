module

public import StableMatchingRefutation.PairComparableSumEndpoint

/-! # Radial truncation using one retained gap-row damping factor -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace StableMatchingRefutation

/-- Unnormalized retained radial mass over `0 < x ≤ A`. -/
noncomputable def comparableDampedRadial (A q : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ in Ioc 0 A, ENNReal.ofReal (min 1 (q*x) / x)

private theorem dampedRadial_low (A q : ℝ) (_hA : 0 ≤ A) (hq : 0 ≤ q) :
    comparableDampedRadial A q ≤ ENNReal.ofReal (q*A) := by
  calc
    _ ≤ ∫⁻ _ : ℝ in Ioc 0 A, ENNReal.ofReal q := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hx.1).2 (min_le_right _ _))
    _ = _ := by simp [Real.volume_Ioc, ENNReal.ofReal_mul hq]

/-- On any positive interval with ordered endpoints, the undamped mass is its
logarithmic width. -/
theorem comparable_radial_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ x : ℝ in Ioc a b, ENNReal.ofReal x⁻¹) = ENNReal.ofReal (Real.log (b/a)) := by
  have hc : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ fun _ h ↦ (ha.trans_le h.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h ↦ inv_nonneg.mpr (ha.le.trans h.1.le)),
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

/-- Split at `x=1/q`, with the short interval case `Aq<1` included. -/
theorem comparableDampedRadial_le {A q : ℝ} (hA : 0 ≤ A) (hq : 0 < q) :
    comparableDampedRadial A q ≤ ENNReal.ofReal (1 + max (Real.log (A*q)) 0) := by
  by_cases h : A ≤ q⁻¹
  · apply (dampedRadial_low A q hA hq.le).trans (ENNReal.ofReal_le_ofReal ?_)
    have h' := mul_le_mul_of_nonneg_left h hq.le
    rw [mul_inv_cancel₀ hq.ne'] at h'
    linarith [le_max_right (Real.log (A*q)) 0]
  have hcut : q⁻¹ ≤ A := le_of_lt (lt_of_not_ge h)
  have hpos : 0 < q⁻¹ := inv_pos.mpr hq
  have hdis : Disjoint (Ioc (0 : ℝ) q⁻¹) (Ioc q⁻¹ A) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_lt_of_ge h₁.2) h₂.1
  unfold comparableDampedRadial
  rw [← Ioc_union_Ioc_eq_Ioc hpos.le hcut, lintegral_union measurableSet_Ioc hdis]
  have hsmall := dampedRadial_low q⁻¹ q hpos.le hq.le
  rw [mul_inv_cancel₀ hq.ne', ENNReal.ofReal_one] at hsmall
  have htail : (∫⁻ x : ℝ in Ioc q⁻¹ A, ENNReal.ofReal (min 1 (q*x)/x)) ≤
      ENNReal.ofReal (Real.log (A*q)) := by
    calc
      _ ≤ ∫⁻ x : ℝ in Ioc q⁻¹ A, ENNReal.ofReal x⁻¹ := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro x hx
        apply ENNReal.ofReal_le_ofReal
        rw [← one_div]
        exact div_le_div_of_nonneg_right (min_le_left ..) (hpos.le.trans hx.1.le)
      _ = _ := by rw [comparable_radial_inv_Ioc hpos hcut, div_inv_eq_mul]
  refine (add_le_add hsmall htail).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (Real.log (A*q)) 0])
  exact Real.log_nonneg (by simpa [mul_comm, hq.ne'] using mul_le_mul_of_nonneg_right hcut hq.le)

/-- The low radial region `qx ≤ t` costs at most `1+log(t)`, uniformly in q. -/
theorem comparableDampedRadial_exterior_le {q t : ℝ} (hq : 0 < q) (ht : 1 ≤ t) :
    comparableDampedRadial (t/q) q ≤ ENNReal.ofReal (1+Real.log t) := by
  simpa [hq.ne', max_eq_left (Real.log_nonneg ht)] using
    (comparableDampedRadial_le (A := t/q) (by positivity) hq)

/-- The portion with `qx ≤ 1` costs at most one, independently of the angular proportion. -/
theorem comparableDampedRadial_inv_le_one {q : ℝ} (hq : 0 < q) :
    comparableDampedRadial q⁻¹ q ≤ 1 := by
  simpa using comparableDampedRadial_exterior_le hq (t := 1) le_rfl

/-- An affine bound for log-plus, with equality in the log-Jensen step at `y=k`. -/
theorem comparableLogPlus_le_tangent {y k : ℝ} (hy : 0 ≤ y) (hk : 0 ≤ k) :
    max (Real.log y) 0 ≤ Real.log (1+k) + (y-k)/(1+k) := by
  have hk1 : 0 < 1+k := by linarith
  have hy1 : 0 < 1+y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hy1 hk1)
  rw [Real.log_div hy1.ne' hk1.ne'] at h
  have h' : (1+y)/(1+k)-1 = (y-k)/(1+k) := by field_simp; ring
  rw [h'] at h
  suffices max (Real.log y) 0 ≤ Real.log (1+y) by linarith
  have hn := Real.log_nonneg (show 1 ≤ 1+y by linarith)
  apply max_le _ hn
  rcases hy.eq_or_lt with he | he
  · simp [← he]
  · exact Real.log_le_log he (by linarith)

/-- The beta first moment, in unnormalized form with no distribution formalism:
if the density is `q^i(1-q)^j`, its mean is `(i+1)/(i+j+2)`. -/
theorem comparableBetaFirstMoment (i j : ℕ) :
    ((i : ℝ)+j+2) * (∫ q : ℝ in 0..1, q * (q^i*(1-q)^j)) =
      ((i : ℝ)+1) * (∫ q : ℝ in 0..1, q^i*(1-q)^j) := by
  simp_rw [← mul_assoc, ← pow_succ', comparableUnitBetaIntegral]
  rw [show i+1+j+1 = (i+j+1)+1 by omega, Nat.factorial_succ (i+j+1), Nat.factorial_succ i]
  push_cast
  field_simp
  ring

private theorem betaAffine (i j : ℕ) (c n k d : ℝ)
    (hm : n * (∫ q : ℝ in 0..1, q * (q^i*(1-q)^j)) =
      k * (∫ q : ℝ in 0..1, q^i*(1-q)^j)) :
    (∫ q : ℝ in 0..1, (c + (n*q-k)/d) * (q^i*(1-q)^j)) =
      c * (∫ q : ℝ in 0..1, q^i*(1-q)^j) := by
  let w := fun q : ℝ ↦ q^i*(1-q)^j
  calc
    _ = ∫ q : ℝ in 0..1, c*w q + (n*(q*w q)-k*w q)/d := by
      apply intervalIntegral.integral_congr
      intro q hq; dsimp [w]; ring
    _ = _ := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_div,
        intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · rw [show n * (∫ q : ℝ in 0..1, q*w q) = k * (∫ q : ℝ in 0..1, w q) from hm]
        simp [w]
      all_goals apply Continuous.intervalIntegrable; dsimp [w]; fun_prop

/-- Integrate log-plus with beta weight, with an arbitrary nonnegative additive offset.
For `c=0` this is the unnormalized Jensen bound, and `c=1` bounds the radial cost. -/
theorem comparableBetaLogPlus_le (i j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ q : ℝ in Ioc 0 1, ENNReal.ofReal ((c+max (Real.log (((i : ℝ)+j+2)*q)) 0) *
      (q^i*(1-q)^j))) ≤ ENNReal.ofReal ((c+Real.log (1+((i : ℝ)+1))) *
      ((i.factorial : ℝ)*j.factorial/(i+j+1).factorial)) := by
  let n : ℝ := i+j+2
  let k : ℝ := i+1
  let d : ℝ := 1+k
  let C := c+Real.log d
  let g (q : ℝ) := (C+(n*q-k)/d) * (q^i*(1-q)^j)
  have ht (q : ℝ) (hq : q ∈ Ioc 0 1) :
      (c+max (Real.log (n*q)) 0)*(q^i*(1-q)^j) ≤ g q := by
    have h := comparableLogPlus_le_tangent (y := n*q) (k := k) (by
      dsimp [n]; have := hq.1; positivity) (by dsimp [k]; positivity)
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hq.1.le _) (pow_nonneg
      (sub_nonneg.mpr hq.2) _))
    dsimp [C,d]; linarith
  have hg : Continuous g := by dsimp [g]; fun_prop
  calc
    _ ≤ ∫⁻ q : ℝ in Ioc 0 1, ENNReal.ofReal (g q) :=
      setLIntegral_mono' measurableSet_Ioc fun q hq ↦ ENNReal.ofReal_le_ofReal (ht q hq)
    _ = ENNReal.ofReal (∫ q : ℝ in 0..1, g q) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      symm
      apply ofReal_integral_eq_lintegral_ofReal (hg.continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun q hq ↦ le_trans ?_ (ht q hq)
      exact mul_nonneg (add_nonneg hc (le_max_right _ _))
        (mul_nonneg (pow_nonneg hq.1.le _) (pow_nonneg (sub_nonneg.mpr hq.2) _))
    _ = _ := by
      dsimp only [g]
      rw [betaAffine i j C n k d (comparableBetaFirstMoment i j), comparableUnitBetaIntegral]

/-- Integrating the entire retained radial envelope needs only the beta first moment;
no concentration around the saddle point is assumed. -/
theorem comparableBetaDampedRadial_le (i j : ℕ) :
    (∫⁻ q : ℝ in Ioc 0 1, comparableDampedRadial ((i : ℝ)+j+2) q *
      ENNReal.ofReal (q^i*(1-q)^j)) ≤ ENNReal.ofReal ((1+Real.log (1+((i : ℝ)+1))) *
        ((i.factorial : ℝ)*j.factorial/(i+j+1).factorial)) := by
  apply le_trans _ (comparableBetaLogPlus_le i j (c := 1) zero_le_one)
  apply setLIntegral_mono' measurableSet_Ioc
  intro q hq
  rw [ENNReal.ofReal_mul (by linarith [le_max_right (Real.log (((i : ℝ)+j+2)*q)) 0] :
    0 ≤ 1+max (Real.log (((i : ℝ)+j+2)*q)) 0)]
  exact mul_le_mul_of_nonneg_right (comparableDampedRadial_le (by positivity) hq.1) bot_le

/-- Including the binomial multiplicity leaves `(1+log(1+k))/k` with `k=i+1`. -/
theorem comparableChoose_betaDampedRadial_le (i j : ℕ) :
    ((i+j+1).choose j : ℝ≥0∞) *
      (∫⁻ q : ℝ in Ioc 0 1, comparableDampedRadial ((i : ℝ)+j+2) q *
        ENNReal.ofReal (q^i*(1-q)^j)) ≤
      ENNReal.ofReal ((1+Real.log (1+((i : ℝ)+1)))/((i : ℝ)+1)) := by
  refine (mul_le_mul_of_nonneg_left (comparableBetaDampedRadial_le i j) bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have h := comparableChoose_mul_beta j i
  rw [Nat.add_comm j i, mul_comm (j.factorial : ℝ) (i.factorial : ℝ)] at h
  linear_combination (1+Real.log (1+((i : ℝ)+1)))*h

open Finset in
/-- Summing the damping upper envelope over any set of positive complementary sizes
preserves its leading harmonic-square coefficient; the extra cost is at most `2Hₙ`. -/
theorem comparableDampedSizeSum_le {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 n) :
    (∑ k ∈ s, (1+Real.log (1+(k : ℝ)))/k) ≤ comparableLogSizeSum n + 2*harmonic n := by
  have hsub : (∑ k ∈ s, (k : ℝ)⁻¹) ≤ harmonic n := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    exact sum_le_sum_of_subset_of_nonneg hs fun k _ _ ↦ by positivity
  calc
    _ ≤ ∑ k ∈ s, (Real.log k / k + 2*(k : ℝ)⁻¹) := by
      apply sum_le_sum
      intro k hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp (hs hk)).1
      have hk0 : (0 : ℝ) < k := by linarith
      have hle := Real.log_le_log (show (0 : ℝ) < 1+k by positivity)
        (show 1+(k : ℝ) ≤ 2*k by linarith)
      rw [Real.log_mul (by norm_num) hk0.ne'] at hle
      have hl : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      rw [← div_eq_mul_inv, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hk0.le
    _ = _ + 2*∑ k ∈ s, (k : ℝ)⁻¹ := by rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (comparableLogSizeSum_subset hs)
      (mul_le_mul_of_nonneg_left hsub (by norm_num))

end StableMatchingRefutation
