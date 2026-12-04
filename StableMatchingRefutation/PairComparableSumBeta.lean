module

public import StableMatchingRefutation.PairComparableSum

/-! # Beta normalization in the deterministic comparable-size integral

Craig Lennon, *On the Likely Number of Stable Marriages* (2007), equations
(5.2.19)–(5.2.21). The variables below are `m = μ - 1` and `j = n - μ - 1`.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace StableMatchingRefutation

/-- The integer beta integral with both endpoints included. -/
theorem comparableUnitBetaIntegral (m j : ℕ) :
    (∫ x : ℝ in 0..1, x^m * (1-x)^j) =
      (m.factorial : ℝ) * j.factorial / (m + j + 1).factorial := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = Complex.betaIntegral (m + 1) (j + 1) := by
      simp [Complex.betaIntegral]
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; positivity) (by simp; positivity),
        show (m : ℂ) + 1 + (j + 1) = ((m+j+1 : ℕ) : ℂ) + 1 by push_cast; ring]
      rw [Complex.Gamma_nat_eq_factorial m, Complex.Gamma_nat_eq_factorial j,
        Complex.Gamma_nat_eq_factorial (m+j+1)]
      push_cast
      rfl

/-- The integral of the ratio density over any finite nonnegative interval has at
most the full beta mass, via the substitution `y = u / (1 + u)`. -/
theorem comparableBetaPrimeInterval_le (m j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u : ℝ in a..b, u^m / (1+u)^(m+j+2)) ≤
      (m.factorial : ℝ) * j.factorial / (m + j + 1).factorial := by
  let f (x : ℝ) := x / (1+x)
  let g (y : ℝ) := y^m * (1-y)^j
  have hx : ∀ x ∈ uIcc a b, 0 < 1+x := by
    rw [uIcc_of_le hab]
    exact fun x h ↦ by linarith [h.1]
  have hder : ∀ x ∈ uIcc a b, HasDerivAt f ((1+x)⁻¹^2) x := by
    intro x h
    have hd := (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) (hx x h).ne'
    convert! hd using 1
    simp [field]
  have hmono : f a ≤ f b := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith
  calc
    _ = ∫ x in a..b, (g ∘ f) x * ((1+x)⁻¹)^2 := by
      apply intervalIntegral.integral_congr
      intro x h
      have h1 : 1 - f x = (1+x)⁻¹ := by
        dsimp [f]
        field_simp [(hx x h).ne']
        ring
      change _ = ((f x)^m * (1-f x)^j) * _
      rw [h1]
      simp only [f, mul_pow, pow_add, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
      ring
    _ = ∫ y in f a..f b, g y := intervalIntegral.integral_comp_mul_deriv hder
      (((continuousOn_const.add continuousOn_id).inv₀ (fun x h ↦ (hx x h).ne')).pow 2)
      (by dsimp [g]; fun_prop)
    _ ≤ ∫ y in 0..1, g y := by
      apply intervalIntegral.integral_mono_interval (by dsimp [f]; positivity) hmono
        ((div_le_one (by linarith)).2 (by linarith))
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y h ↦ ?_
        exact mul_nonneg (pow_nonneg h.1.le _) (pow_nonneg (sub_nonneg.mpr h.2) _)
      · exact (show Continuous g by dsimp [g]; fun_prop).intervalIntegrable 0 1
    _ = _ := comparableUnitBetaIntegral m j

/-- The binomial size multiplicity exactly cancels the beta mass, leaving the
reciprocal of the complementary size. -/
theorem comparableChoose_mul_beta (m j : ℕ) :
    ((m+j+1).choose m : ℝ) * ((m.factorial : ℝ) * j.factorial / (m+j+1).factorial) =
      ((j : ℝ) + 1)⁻¹ := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := m+j+1) (k := m) (by omega)
  rw [show m+j+1-m = j+1 by omega, Nat.factorial_succ] at h
  have h' : ((m+j+1).choose m : ℝ) * m.factorial * (((j : ℝ)+1) * j.factorial) =
      (m+j+1).factorial := by exact_mod_cast h
  field_simp
  linarith only [h']

/-- Finite, sharp upper version of (5.2.19)–(5.2.21). Multiplying the whole
rectangle integral by its binomial multiplicity costs at most `log(k)/k`.
No concentration estimate on the ratio coordinate is needed for this direction. -/
theorem comparableChoose_mul_rectangle_le (m j : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hm : 0 < m) (hcenter : m+j+2 ≤ 2*m)
    (hlog : 2 ≤ Real.log (m+j+2 : ℕ)) :
    let n : ℝ := m+j+2
    let k : ℝ := j+1
    ((m+j+1).choose m : ℝ) *
      ((∫ x : ℝ in (m / (k+1))..(n / (Real.log n)^2), x⁻¹) *
        ∫ u : ℝ in a..b, u^m / (1+u)^(m+j+2)) ≤ Real.log k / k := by
  dsimp only
  let n : ℝ := m+j+2
  let k : ℝ := j+1
  have hn : 0 < n := by dsimp [n]; positivity
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog' : 2 ≤ Real.log n := by simpa [n] using hlog
  have hcen : n ≤ 2*(m : ℝ) := by dsimp [n]; exact_mod_cast hcenter
  have hx0 : 0 < (m : ℝ)/(k+1) := by positivity
  have hx1 : 0 < n/(Real.log n)^2 := by
    have : 0 < Real.log n := by linarith
    positivity
  have hwidth : (∫ x : ℝ in (m/(k+1))..(n/(Real.log n)^2), x⁻¹) ≤ Real.log k := by
    rw [integral_inv (fun h ↦ (not_le.mpr (lt_min hx0 hx1)) h.1)]
    exact comparableRadialLogWidth_le hm' hcen hk hlog' hn
  have hangle : 0 ≤ ∫ u : ℝ in a..b, u^m / (1+u)^(m+j+2) := by
    apply intervalIntegral.integral_nonneg hab
    intro u hu
    have : 0 ≤ u := ha.trans hu.1
    positivity
  have h := mul_le_mul hwidth (comparableBetaPrimeInterval_le m j ha hab) hangle
    (Real.log_nonneg hk)
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg ((m+j+1).choose m))).trans_eq ?_
  calc
    _ = Real.log k * (((m+j+1).choose m : ℝ) *
          ((m.factorial : ℝ) * j.factorial / (m+j+1).factorial)) := by ring
    _ = _ := by rw [comparableChoose_mul_beta]; rfl

/-- The deterministic part of the comparable central contribution for complementary
size `k = n - μ`, already multiplied by its binomial size factor. -/
noncomputable def comparableCentralRectangle (n k : ℕ) (a b : ℝ) : ℝ :=
  ((n-1).choose (n-k-1) : ℝ) *
    ((∫ x : ℝ in ((n-k-1 : ℕ) / ((k : ℝ)+1))..((n : ℝ)/(Real.log n)^2), x⁻¹) *
      ∫ u : ℝ in a..b, u^(n-k-1) / (1+u)^n)

/-- The central rectangle upper bound expressed directly using complementary size. -/
theorem comparableCentralRectangle_le {n k : ℕ} {a b : ℝ} (hk1 : 1 ≤ k)
    (hcs : n ≤ 2*(n-k-1) ∧ k+2 ≤ n) (hlog : 2 ≤ Real.log n) (ha : 0 ≤ a) (hb : a ≤ b) :
    comparableCentralRectangle n k a b ≤ Real.log k / k := by
  let m := n-k-1
  let j := k-1
  have hn : m+j+2 = n := by dsimp [m,j]; omega
  have hk' : j+1 = k := by dsimp [j]; omega
  have hmj : m+j+1 = n-1 := by omega
  have he := comparableChoose_mul_rectangle_le m j ha hb
    (by dsimp [m]; omega) (by rw [hn]; exact hcs.1) (by simpa [hn] using hlog)
  dsimp only at he
  have hnr : (m : ℝ)+j+2 = n := by exact_mod_cast hn
  have hkr : (j : ℝ)+1 = k := by exact_mod_cast hk'
  simpa only [hmj, hn, hnr, hkr, m, comparableCentralRectangle] using he

/-- Sum the exact central rectangle bound over any permitted size set, with arbitrary
nonnegative ratio windows (including windows depending on size). -/
theorem sum_comparableCentralRectangle_le {n : ℕ} {s : Finset ℕ} {a b : ℕ → ℝ}
    (hs : s ⊆ Finset.Icc 1 n) (hcenter : ∀ k ∈ s, n ≤ 2*(n-k-1) ∧ k+2 ≤ n)
    (hlog : 2 ≤ Real.log n) (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, a k ≤ b k) :
    ∑ k ∈ s, comparableCentralRectangle n k (a k) (b k) ≤ comparableLogSizeSum n :=
  (Finset.sum_le_sum fun k hk ↦ comparableCentralRectangle_le (Finset.mem_Icc.mp (hs hk)).1
    (hcenter k hk) hlog (ha k hk) (hb k hk)).trans (comparableLogSizeSum_subset hs)

open scoped Topology

/-- Summed central rectangles with their actual derangement proportions have
normalized one-orientation upper coefficient `exp(-1)/2`. This is the deterministic
part of (5.2.22), before the sharp single-orientation integral prefactor. -/
theorem eventually_derangementCentralRectangle_le {s : ℕ → Finset ℕ} {a b : ℕ → ℕ → ℝ}
    (hgood : ∀ᶠ n in atTop, ∀ k ∈ s n, 1 ≤ k ∧ k+2 ≤ n ∧ n ≤ 2*(n-k-1) ∧
      0 ≤ a n k ∧ a n k ≤ b n k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∑ k ∈ s n, ((numDerangements (n-k) : ℝ) / (n-k).factorial) *
        comparableCentralRectangle n k (a n k) (b n k)) / (Real.log n)^2 ≤
      Real.exp (-1) / 2 + ε := by
  let C := Real.exp (-1) + ε
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd := (tendsto_order.mp numDerangements_tendsto_inv_e).2 C
    (by dsimp [C]; linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hd
  have hlim := tendsto_comparableLogSizeSum_div_log_sq.const_mul C
  have hev := (tendsto_order.mp hlim).2 (Real.exp (-1)/2+ε)
    (by dsimp [C]; linarith)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hgood, hlog.eventually_ge_atTop 2, eventually_ge_atTop (2*N), hev]
    with n hn hln hnN hbound
  have hs : s n ⊆ Finset.Icc 1 n := fun k hk ↦
    Finset.mem_Icc.mpr ⟨(hn k hk).1, by have := (hn k hk).2.1; omega⟩
  have hsum : (∑ k ∈ s n, ((numDerangements (n-k) : ℝ) / (n-k).factorial) *
      comparableCentralRectangle n k (a n k) (b n k)) ≤ C * comparableLogSizeSum n := by
    calc
      _ ≤ ∑ k ∈ s n, C * (Real.log k / k) := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hk1,hkn,hcen,h0,hab⟩ := hn k hk
        have hr := comparableCentralRectangle_le hk1 ⟨hcen,hkn⟩ hln h0 hab
        have hd' := (hN (n-k) (by omega)).le
        exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans
          (mul_le_mul_of_nonneg_right hd' (div_nonneg (Real.log_nonneg (by exact_mod_cast hk1))
            (Nat.cast_nonneg k)))
      _ = C * ∑ k ∈ s n, Real.log k / k := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (comparableLogSizeSum_subset hs) hC
  refine (div_le_div_of_nonneg_right hsum (sq_nonneg _)).trans ?_
  simpa only [mul_div_assoc] using hbound.le

/-- The normalized one-orientation sum left by the angular expectation in (5.2.17). -/
noncomputable def comparableDerangementRectangleSum (s : Finset ℕ) (n : ℕ)
    (a b : ℕ → ℝ) : ℝ :=
  (∑ k ∈ s, ((numDerangements (n-k) : ℝ) / (n-k).factorial) *
    comparableCentralRectangle n k (a k) (b k)) / (Real.log n)^2

/-- A discharge rule for (5.2.23). The remaining analytic inputs are an additive
normalized residual tending to zero and a uniform one-orientation upper prefactor
tending to `exp(-1)`. The factor two counts the two orientations. -/
theorem comparableUpper_of_rectangle_reduction {s : ℕ → Finset ℕ} {a b : ℕ → ℕ → ℝ}
    {z r c : ℕ → ℝ}
    (hgood : ∀ᶠ n in atTop, ∀ k ∈ s n, 1 ≤ k ∧ k+2 ≤ n ∧ n ≤ 2*(n-k-1) ∧
      0 ≤ a n k ∧ a n k ≤ b n k)
    (hr : Tendsto r atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 (Real.exp (-1))))
    (hz : ∀ᶠ n in atTop, z n / ((n : ℝ)*Real.log n)^2 ≤
      r n + 2*c n * comparableDerangementRectangleSum (s n) n (a n) (b n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, z n / ((n : ℝ)*Real.log n)^2 ≤ Real.exp (-2) + ε := by
  let d := Real.exp (-1)
  have hd : 0 < d := Real.exp_pos _
  let η := ε / (4*(d+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : 2*d*η < ε := by
    have he : η*(4*(d+1)) = ε := by dsimp [η]; field_simp
    nlinarith [mul_pos hd hη]
  have hC := eventually_derangementCentralRectangle_le hgood hη
  have hlim := hr.add ((hc.const_mul 2).mul_const (d/2+η))
  have hdd : Real.exp (-2) = d*d := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hgt := (tendsto_order.mp hlim).2 (Real.exp (-2)+ε) (by
    rw [hdd]
    change 0+2*d*(d/2+η) < d*d+ε
    linarith)
  filter_upwards [hz, hC, hgt, (tendsto_order.mp hc).1 0 hd] with n hn hC hgt hcn
  exact hn.trans ((add_le_add (le_refl (r n)) (mul_le_mul_of_nonneg_left hC
    (show 0 ≤ 2*c n by positivity))).trans hgt.le)

end StableMatchingRefutation
