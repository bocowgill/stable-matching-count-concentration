module

public import StableMatchingRefutation.TwoMark.PairDensity
public import StableMatchingRefutation.ComparableAngleCaps

/-! # Lower bound for the comparable-pair row corrections

Two matchings omit at most two entries of any column across all rows. The square and mixed
penalties can therefore be summed with a deterministic loss of at most two full moments.
-/

@[expose] public section

open StableMarriage Finset Filter
open scoped BigOperators Topology

namespace StableMatchingRefutation

variable {n m : ℕ}

/-- The sum of surviving row statistics loses at most two complete column totals. -/
theorem comparable_sum_freeRows_ge (A B : Matching n) (I : Finset (Fin n))
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ((I.card : ℝ) - 2) * ∑ j, f j ≤ ∑ i ∈ I, pairUnmarkedRowSum A B i f := by
  have hrow (i : Fin n) : pairRowLoss A B i f ≤ f (A i) + f (B i) := by
    by_cases hi : A i = B i
    · simp [pairRowLoss, pairOmittedWomen, hi, hf]
    · simp [pairRowLoss, pairOmittedWomen, hi]
  have hloss : (∑ i ∈ I, pairRowLoss A B i f) ≤ 2 * ∑ j, f j := calc
    _ ≤ ∑ i ∈ I, (f (A i) + f (B i)) := sum_le_sum fun i _ ↦ hrow i
    _ ≤ ∑ i, (f (A i) + f (B i)) :=
      sum_le_univ_sum_of_nonneg fun i ↦ add_nonneg (hf _) (hf _)
    _ = _ := by rw [sum_add_distrib, Equiv.sum_comp A f, Equiv.sum_comp B f, two_mul]
  simp_rw [pairUnmarkedRowSum_eq_sub]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_mul, two_mul] at *
  linarith

/-- Rescaling the surviving coordinates to sum to one only increases each surviving
nonnegative coordinate. The zero-mass case is harmless: all those coordinates are zero. -/
theorem comparable_coord_le_rescaled (I : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hs : ∑ j, f j ≤ 1) {j : Fin n} (hj : j ∈ I) :
    f j ≤ f j / ∑ k ∈ I, f k := by
  have hj' := single_le_sum (f := f) (fun i _ ↦ hf i) hj
  have hI : (∑ k ∈ I, f k) ≤ 1 := (sum_le_univ_sum_of_nonneg hf).trans hs
  by_cases hp : 0 < ∑ k ∈ I, f k
  · exact (le_div_iff₀ hp).2 (by simpa using mul_le_mul_of_nonneg_left hI (hf j))
  · have hzero : f j = 0 := le_antisymm (hj'.trans (le_of_not_gt hp)) (hf j)
    simp [hzero]

private theorem embedded_sum_le (e : Fin m ↪ Fin n) (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j, f (e j) ≤ ∑ j, f j := by
  calc
    _ = ∑ j ∈ univ.map e, f j := by rw [sum_map]
    _ ≤ _ := sum_le_univ_sum_of_nonneg hf

/-- The common square term uses every row; the overlap and second square use moved
rows only. This is the unnormalized surviving-column lower bound for any row selection.
On the gap support `e`, a convex mixture with a nonnegative full direction satisfies
`(1-α)q ≤ r`; no off-support overlap is needed. -/
theorem comparable_surviving_quadratics_ge (A B : Matching n) (M : Finset (Fin n))
    (e : Fin m ↪ Fin n) (hM : M.card = m) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (p r : Fin n → ℝ) (q : Fin m → ℝ) {α : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hr : ∀ j, 0 ≤ r j) (hq : ∀ j, 0 ≤ q j)
    (hα : α ≤ 1) (hmix : ∀ j, (1 - α) * q j ≤ r (e j)) :
    ((m : ℝ) - 2) * (∑ j, p j ^ 2) +
      ((m : ℝ) - 2) * (1 - α) * (∑ j, p (e j) * q j) +
      ((n : ℝ) - 2) * (1 - α)^2 * (∑ j, q j ^ 2) ≤
      (∑ i, pairUnmarkedRowSum A B i (fun j ↦ r j ^ 2)) +
      (∑ i ∈ M, pairUnmarkedRowSum A B i (fun j ↦ r j * p j)) +
      ∑ i ∈ M, pairUnmarkedRowSum A B i (fun j ↦ p j ^ 2) := by
  have ha : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have hmn : 0 ≤ (m : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hnn : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hsq : (1 - α)^2 * ∑ j, q j^2 ≤ ∑ j, r j^2 := calc
    _ = ∑ j, ((1 - α) * q j)^2 := by rw [Finset.mul_sum]; simp_rw [mul_pow]
    _ ≤ ∑ j, r (e j)^2 := sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (mul_nonneg ha (hq j)) (hmix j) _
    _ ≤ _ := embedded_sum_le e (fun j ↦ r j^2) fun j ↦ sq_nonneg _
  have hxp : (1 - α) * (∑ j, p (e j) * q j) ≤ ∑ j, r j * p j := calc
    _ = ∑ j, ((1 - α) * q j) * p (e j) := by rw [Finset.mul_sum]; congr 1; ext; ring
    _ ≤ ∑ j, r (e j) * p (e j) := sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hmix j) (hp _)
    _ ≤ _ := embedded_sum_le e (fun j ↦ r j * p j) fun j ↦ mul_nonneg (hr _) (hp _)
  have h₁ := comparable_sum_freeRows_ge A B univ (fun j ↦ r j^2) fun j ↦ sq_nonneg _
  have h₂ := comparable_sum_freeRows_ge A B M (fun j ↦ r j*p j) fun j ↦ mul_nonneg (hr _) (hp _)
  have h₃ := comparable_sum_freeRows_ge A B M (fun j ↦ p j^2) fun j ↦ sq_nonneg _
  simp only [card_univ, Fintype.card_fin] at h₁
  rw [hM] at h₂ h₃
  linarith only [(mul_le_mul_of_nonneg_left hsq hnn).trans h₁,
    (mul_le_mul_of_nonneg_left hxp hmn).trans h₂, h₃]

/-- The surviving coordinate normalized by its own row's post-omission total. -/
noncomputable def comparableRenorm (A B : Matching n) (i : Fin n) (f : Fin n → ℝ)
    (j : Fin n) : ℝ := f j / pairUnmarkedRowSum A B i f

/-- A moved row uses both directions and their cross term. A common row uses only
the mixed spouse direction. The moved branch unfolds to `comparableRowPenalty`. -/
noncomputable def comparableNormalizedRowCost (A B : Matching n) (M : Finset (Fin n))
    (p r : Fin n → ℝ) (i : Fin n) : ℝ :=
  let u := comparableRenorm A B i r
  let v := comparableRenorm A B i p
  pairUnmarkedRowSum A B i (fun j ↦ u j ^ 2) +
    if i ∈ M then pairUnmarkedRowSum A B i (fun j ↦ u j * v j) +
      pairUnmarkedRowSum A B i (fun j ↦ v j ^ 2) else 0

private theorem comparable_renorm_mono (A B : Matching n) (i : Fin n) (f : Fin n → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hs : ∑ j, f j ≤ 1) {j : Fin n}
    (hj : j ∈ univ \ pairOmittedWomen A B i) : f j ≤ comparableRenorm A B i f j :=
  comparable_coord_le_rescaled _ f hf hs hj

/-- Row normalization increases every surviving contribution. This theorem is valid also
for a zero surviving marginal (all of its surviving coordinates vanish). -/
theorem comparable_normalizedRowCosts_ge_raw (A B : Matching n) (M : Finset (Fin n))
    (p r : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (hr : ∀ j, 0 ≤ r j)
    (hps : ∑ j, p j ≤ 1) (hrs : ∑ j, r j ≤ 1) :
    (∑ i, pairUnmarkedRowSum A B i (fun j ↦ r j ^ 2)) +
      (∑ i ∈ M, pairUnmarkedRowSum A B i (fun j ↦ r j * p j)) +
      (∑ i ∈ M, pairUnmarkedRowSum A B i (fun j ↦ p j ^ 2)) ≤
      ∑ i, comparableNormalizedRowCost A B M p r i := by
  simp only [comparableNormalizedRowCost, sum_add_distrib, sum_ite_mem, univ_inter]
  rw [← add_assoc]
  gcongr <;> apply sum_le_sum <;> intro j hj
  · exact pow_le_pow_left₀ (hr _) (comparable_renorm_mono A B _ r hr hrs hj) _
  · exact mul_le_mul (comparable_renorm_mono A B _ r hr hrs hj)
      (comparable_renorm_mono A B _ p hp hps hj) (hp _)
      ((hr _).trans (comparable_renorm_mono A B _ r hr hrs hj))
  · exact pow_le_pow_left₀ (hp _) (comparable_renorm_mono A B _ p hp hps hj) _

/-- In the existing angular normalization the three coefficients tend to one. The
first score is the minima square statistic with mean tending to two; the overlap and
the gap-square score have means tending respectively to one and two. -/
theorem comparable_angularScore_le_sum_rowCosts (A B : Matching n) (M : Finset (Fin n))
    (e : Fin m ↪ Fin n) (hM : M.card = m) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (p r : Fin n → ℝ) (q : Fin m → ℝ) {α : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hr : ∀ j, 0 ≤ r j) (hq : ∀ j, 0 ≤ q j)
    (hps : ∑ j, p j ≤ 1) (hrs : ∑ j, r j ≤ 1) (hα : α ≤ 1)
    (hmix : ∀ j, (1 - α) * q j ≤ r (e j)) :
    (((m : ℝ) - 2) / n) * pittelAngularSquareScore p +
      ((((m : ℝ) - 2) / n) * (1 - α)) * comparableAngularOverlap e (p,q) +
      ((((n : ℝ) - 2) / m) * (1 - α)^2) * pittelAngularSquareScore q ≤
      ∑ i, comparableNormalizedRowCost A B M p r i := by
  have hh := (comparable_surviving_quadratics_ge A B M e hM hm hn p r q hp hr hq hα hmix).trans
    (comparable_normalizedRowCosts_ge_raw A B M p r hp hr hps hrs)
  refine le_trans (le_of_eq ?_) hh
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold comparableAngularOverlap pittelAngularSquareScore
  field_simp

/-- Uniform bulk coefficients: the loss of two labels is negligible in each quadratic
direction, and the mixture is asymptotically all gaps. -/
theorem tendsto_comparable_rowCorrection_coefficients (m : ℕ → ℕ) (α : ℕ → ℝ)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 1)) (hα : Tendsto α atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((m n : ℝ) - 2) / n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ (((m n : ℝ) - 2) / n) * (1 - α n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ (((n : ℝ) - 2) / m n) * (1 - α n)^2) atTop (𝓝 1) := by
  have hsmall := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
  have ha : Tendsto (fun n : ℕ ↦ 1 - α n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hα
  have hA : Tendsto (fun n : ℕ ↦ ((m n : ℝ) - 2) / n) atTop (𝓝 1) := by
    simpa only [sub_div, sub_zero] using hm.sub hsmall
  have hC : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) / m n) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ ↦ (1 - 2 / (n : ℝ)) / ((m n : ℝ) / n)) atTop (𝓝 1) := by
      have h₁ : Tendsto (fun n : ℕ ↦ 1 - 2 / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
        simpa using tendsto_const_nhds.sub hsmall
      have h₂ := h₁.div hm (by norm_num : (1 : ℝ) ≠ 0)
      change Tendsto (fun n : ℕ ↦ (1 - 2 / (n : ℝ)) / ((m n : ℝ) / n)) atTop
        (𝓝 ((1 : ℝ) / 1)) at h₂
      simpa using h₂
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hh : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    by_cases hmn : (m n : ℝ) = 0
    · simp [hmn]
    · field_simp
  exact ⟨hA, by simpa using hA.mul ha, by simpa using hC.mul (ha.pow 2)⟩

/-- Extend the gap direction by zero on firms outside the moved label set. -/
def comparableGapColumn (e : Fin m ↪ Fin n) (q : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ k, if e k = j then q k else 0

@[simp] theorem comparableGapColumn_on (e : Fin m ↪ Fin n) (q : Fin m → ℝ) (k : Fin m) :
    comparableGapColumn e q (e k) = q k := by
  simp [comparableGapColumn, e.injective.eq_iff]

/-- The normalized worse female spouse score is the convex mixture of the minimum-score
direction and the lifted gap direction. In radial variables `α = ξ / (ξ + η)`. -/
def comparableMixedDirection (e : Fin m ↪ Fin n) (α : ℝ) (p : Fin n → ℝ)
    (q : Fin m → ℝ) (j : Fin n) : ℝ :=
  α * p j + (1-α) * comparableGapColumn e q j

theorem comparableMixedDirection_nonneg (e : Fin m ↪ Fin n) {α : ℝ}
    (ha : α ∈ Set.Icc 0 1) {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (j : Fin n) :
    0 ≤ comparableMixedDirection e α p q j := by
  apply add_nonneg (mul_nonneg ha.1 (hp _)) (mul_nonneg (sub_nonneg.mpr ha.2) ?_)
  exact sum_nonneg fun k _ ↦ by split <;> simp [hq]

theorem sum_comparableMixedDirection_eq_one (e : Fin m ↪ Fin n) (α : ℝ)
    {p : Fin n → ℝ} {q : Fin m → ℝ} (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 1) :
    ∑ j, comparableMixedDirection e α p q j = 1 := by
  have hh : ∑ j, comparableGapColumn e q j = 1 := by
    unfold comparableGapColumn
    rw [sum_comm]
    simpa using hq
  simp only [comparableMixedDirection, sum_add_distrib, ← Finset.mul_sum, hp, hh, mul_one]
  ring

/-- The bulk lower bound for actual simplex directions. The normalized mixed score is
defined, not assumed, and the moved columns can be any embedding. -/
theorem comparable_mixture_angularScore_le (A B : Matching n) (M : Finset (Fin n))
    (e : Fin m ↪ Fin n) (hM : M.card = m) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (p : Fin n → ℝ) (q : Fin m → ℝ) {α : ℝ} (ha : α ∈ Set.Icc 0 1)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1) :
    (((m : ℝ) - 2) / n) * pittelAngularSquareScore p +
      ((((m : ℝ) - 2) / n) * (1 - α)) * comparableAngularOverlap e (p,q) +
      ((((n : ℝ) - 2) / m) * (1 - α)^2) * pittelAngularSquareScore q ≤
      ∑ i, comparableNormalizedRowCost A B M p (comparableMixedDirection e α p q) i := by
  apply comparable_angularScore_le_sum_rowCosts A B M e hM hm hn p _ q hp
    (comparableMixedDirection_nonneg e ha hp hq) hq hp1.le
    (sum_comparableMixedDirection_eq_one e α hp1 hq1).le ha.2
  intro j
  simp only [comparableMixedDirection, comparableGapColumn_on]
  linarith [mul_nonneg ha.1 (hp (e j))]

/-- In the raw radial coordinates, normalization gives exactly the mixture used above. -/
theorem comparableMixedDirection_radial (e : Fin m ↪ Fin n) (p : Fin n → ℝ)
    (q : Fin m → ℝ) {ξ η : ℝ} (hs : ξ + η ≠ 0) (j : Fin n) :
    comparableMixedDirection e (ξ / (ξ + η)) p q j =
      (ξ * p j + η * comparableGapColumn e q j) / (ξ + η) := by
  unfold comparableMixedDirection
  field_simp
  ring

/-- A uniform finite bound on the whole angular bulk: replace each score by its bulk
lower bound. Only the three lower deviations are used. -/
theorem comparable_mixture_rowCosts_ge_typical (A B : Matching n) (M : Finset (Fin n))
    (e : Fin m ↪ Fin n) (hM : M.card = m) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (p : Fin n → ℝ) (q : Fin m → ℝ) {α ε : ℝ} (ha : α ∈ Set.Icc 0 1)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1)
    (hp₂ : 2 - ε ≤ pittelAngularSquareScore p) (hq₂ : 2 - ε ≤ pittelAngularSquareScore q)
    (hO : 1 - ε ≤ comparableAngularOverlap e (p,q)) :
    (((m : ℝ) - 2) / n) * (2-ε) +
      ((((m : ℝ) - 2) / n) * (1 - α)) * (1-ε) +
      ((((n : ℝ) - 2) / m) * (1 - α)^2) * (2-ε) ≤
      ∑ i, comparableNormalizedRowCost A B M p (comparableMixedDirection e α p q) i := by
  have hM' : 0 ≤ (m : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hN' : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hα' := sub_nonneg.mpr ha.2
  refine le_trans ?_ (comparable_mixture_angularScore_le A B M e hM hm hn p q ha hp hq hp1 hq1)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp₂ (by positivity))
    (mul_le_mul_of_nonneg_left hO (by positivity))) (mul_le_mul_of_nonneg_left hq₂ (by positivity))

/-- Along any convergent bulk directions, the sum of the actual normalized quadratic
penalties is eventually at least 5−ε. No converse upper estimate is needed for the
upper bound on the probability. -/
theorem eventually_five_sub_le_comparable_rowCosts
    (m : ℕ → ℕ) (A B : (n : ℕ) → Matching n) (M : (n : ℕ) → Finset (Fin n))
    (e : ∀ n, Fin (m n) ↪ Fin n) (p : (n : ℕ) → Fin n → ℝ)
    (q : (n : ℕ) → Fin (m n) → ℝ) (α : ℕ → ℝ)
    (hm : Tendsto (fun n ↦ (m n : ℝ)/n) atTop (𝓝 1)) (hα : Tendsto α atTop (𝓝 0))
    (hp : Tendsto (fun n ↦ pittelAngularSquareScore (p n)) atTop (𝓝 2))
    (hq : Tendsto (fun n ↦ pittelAngularSquareScore (q n)) atTop (𝓝 2))
    (hpq : Tendsto (fun n ↦ comparableAngularOverlap (e n) (p n,q n)) atTop (𝓝 1))
    (hvalid : ∀ᶠ n in atTop, (M n).card = m n ∧ 2 ≤ m n ∧ α n ∈ Set.Icc 0 1 ∧
      (∀ j, 0 ≤ p n j) ∧ (∀ j, 0 ≤ q n j) ∧ (∑ j, p n j = 1) ∧ (∑ j, q n j = 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 5 - ε ≤ ∑ i, comparableNormalizedRowCost (A n) (B n) (M n)
      (p n) (comparableMixedDirection (e n) (α n) (p n) (q n)) i := by
  obtain ⟨ha, hb, hc⟩ := tendsto_comparable_rowCorrection_coefficients m α hm hα
  have hlim := (((ha.mul hp).add (hb.mul hpq)).add (hc.mul hq))
  norm_num at hlim
  filter_upwards [(tendsto_order.1 hlim).1 (5-ε) (by linarith), hvalid,
    eventually_ge_atTop (2 : ℕ)] with n hl hv hn
  obtain ⟨hM, hm', hα', hp', hq', h₁, h₂⟩ := hv
  exact hl.le.trans (comparable_mixture_angularScore_le _ _ _ _ hM hm' hn _ _ hα' hp' hq' h₁ h₂)

/-- A zero-extended gap coordinate is still at most the common coordinate cap. -/
theorem comparableGapColumn_le (e : Fin m ↪ Fin n) (q : Fin m → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (h : ∀ j, q j ≤ τ) (j : Fin n) : comparableGapColumn e q j ≤ τ := by
  by_cases he : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := he
    simpa only [comparableGapColumn_on] using h k
  · simpa [comparableGapColumn, not_exists.mp he] using hτ

/-- A convex mixture of the normalized minima and the lifted gaps inherits their shared cap. -/
theorem comparableMixedDirection_le_cap (e : Fin m ↪ Fin n) {α : ℝ} (ha : α ∈ Set.Icc 0 1)
    {p : Fin n → ℝ} {q : Fin m → ℝ} (hcap : (p,q) ∈ comparableCapEvent n m)
    (hτ : 0 ≤ comparableAngleCap n) (j : Fin n) :
    comparableMixedDirection e α p q j ≤ comparableAngleCap n := calc
  _ ≤ α * comparableAngleCap n + (1-α) * comparableAngleCap n :=
    add_le_add (mul_le_mul_of_nonneg_left (hcap.1 j) ha.1)
      (mul_le_mul_of_nonneg_left (comparableGapColumn_le e q hτ hcap.2 j) (sub_nonneg.mpr ha.2))
  _ = _ := by ring

/-- Uniform size bound on each actual post-omission row penalty throughout the
two-array cap event. The denominator uses exactly the two potentially omitted spouses. -/
theorem comparableNormalizedRowCost_le_cap (A B : Matching n) (M : Finset (Fin n))
    (e : Fin m ↪ Fin n) (p : Fin n → ℝ) (q : Fin m → ℝ) {α : ℝ} (ha : α ∈ Set.Icc 0 1)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1)
    (hcap : (p,q) ∈ comparableCapEvent n m) (hτ : 0 ≤ comparableAngleCap n)
    (hτ' : 0 < 1 - 2 * comparableAngleCap n) (i : Fin n) :
    comparableNormalizedRowCost A B M p (comparableMixedDirection e α p q) i ∈
      Set.Icc 0 (3 * comparableAngleCap n / (1 - 2 * comparableAngleCap n)) := by
  let τ := comparableAngleCap n
  let r := comparableMixedDirection e α p q
  let I := univ \ pairOmittedWomen A B i
  let R := τ / (1 - 2 * τ)
  have hR : 0 ≤ R := div_nonneg hτ hτ'.le
  have hr := comparableMixedDirection_nonneg e ha hp hq
  have hr1 := sum_comparableMixedDirection_eq_one e α hp1 hq1
  have hrc := comparableMixedDirection_le_cap e ha hcap hτ
  have data (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) (hf1 : ∑ j, f j = 1)
      (hfc : ∀ j, f j ≤ τ) :
      (∀ j, 0 ≤ comparableRenorm A B i f j) ∧
      (∀ j, comparableRenorm A B i f j ≤ R) ∧ (∑ j ∈ I, comparableRenorm A B i f j) = 1 := by
    have hS : 1 - 2 * τ ≤ pairUnmarkedRowSum A B i f :=
      sum_compl_ge_of_comparableCap f hf1 hfc (pairOmittedWomen A B i) card_le_two hτ
    have hS' := hτ'.trans_le hS
    exact ⟨fun j ↦ div_nonneg (hf j) hS'.le, fun j ↦
      (div_le_div_of_nonneg_right (hfc j) hS'.le).trans (div_le_div_of_nonneg_left hτ hτ' hS),
      by simp only [comparableRenorm, ← sum_div]; exact div_self hS'.ne'⟩
  obtain ⟨hu, hu', hu1⟩ := data r hr hr1 hrc
  obtain ⟨hv, hv', hv1⟩ := data p hp hp1 hcap.1
  have prodBound (u v : Fin n → ℝ) (hU : ∀ j, 0 ≤ u j) (hV : ∀ j, v j ≤ R)
      (h1 : ∑ j ∈ I, u j = 1) : (∑ j ∈ I, u j * v j) ≤ R := calc
    _ ≤ ∑ j ∈ I, u j * R := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hV j) (hU j)
    _ = R := by rw [← sum_mul, h1, one_mul]
  have cu := prodBound _ _ hu hu' hu1
  have cv := prodBound _ _ hv hv' hv1
  have cm := prodBound _ _ hu hv' hu1
  have hmix : 0 ≤ ∑ j ∈ I, comparableRenorm A B i r j * comparableRenorm A B i p j :=
    sum_nonneg fun j _ ↦ mul_nonneg (hu j) (hv j)
  have hux : 0 ≤ ∑ j ∈ I, comparableRenorm A B i r j ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hvx : 0 ≤ ∑ j ∈ I, comparableRenorm A B i p j ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 3 * τ / (1-2*τ) = 3*R := by dsimp only [R]; ring
  change _ ∈ Set.Icc 0 (3 * τ / (1-2*τ))
  rw [h3]
  change 0 ≤ (∑ j ∈ I, comparableRenorm A B i r j ^ 2) + _ ∧ _ ≤ 3*R
  change 0 ≤ (∑ j ∈ I, comparableRenorm A B i r j ^ 2) +
    (if i ∈ M then (∑ j ∈ I, comparableRenorm A B i r j * comparableRenorm A B i p j) +
      ∑ j ∈ I, comparableRenorm A B i p j ^ 2 else 0) ∧
    (∑ j ∈ I, comparableRenorm A B i r j ^ 2) +
    (if i ∈ M then (∑ j ∈ I, comparableRenorm A B i r j * comparableRenorm A B i p j) +
      ∑ j ∈ I, comparableRenorm A B i p j ^ 2 else 0) ≤ 3 * R
  simp_rw [← sq] at cu cv
  split <;> constructor <;> linarith

end StableMatchingRefutation
