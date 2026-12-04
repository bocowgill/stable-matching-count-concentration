module

public import StableMatchingRefutation.Cap
public import StableMatchingRefutation.Kernel
public import StableMatchingRefutation.Scores
public import StableMatchingRefutation.Truncation

/-! # The concrete truncated count for the stable-matching concentration argument -/

@[expose] public section

open Filter MeasureTheory StableMarriage Set
open scoped Topology

namespace StableMatchingRefutation

noncomputable section

def logSize (n : ℕ) : ℝ := Real.log n
def cutoff (n : ℕ) : ℕ := ⌊logSize n⌋₊
def unitTotal {n : ℕ} (x : ScoreProfile n) (A : Matching n) : ℝ :=
  ∑ j, x (.inr j) (A.symm j)

/-- The three one-mark tests in the paper. Using universal quantifiers instead of maxima
also defines the event for the empty market without a special convention. -/
def Regular {n : ℕ} (x : ScoreProfile n) (A : Matching n) : Prop :=
  logSize n ^ 4 ≤ unitTotal x A ∧
  (∀ i, x (.inl i) (A i) ≤ 16 * logSize n / unitTotal x A) ∧
  ∀ j, x (.inr j) (A.symm j) / unitTotal x A ≤ 12 * logSize n / n

def stableSet {n : ℕ} (p : Profile n) : Finset (Matching n) := by
  classical
  exact Finset.univ.filter (IsStable p)

def retained {n : ℕ} (x : ScoreProfile n) : Finset (Matching n) := by
  classical
  exact (stableSet (profileOfScores x)).filter fun A ↦ Regular x A ∧
    ((shortCycles (profileOfScores x) A (cutoff n)).card : ℝ) ≤ 3/2 * Real.log (cutoff n)

theorem retained_subset {n : ℕ} (x : ScoreProfile n) :
    retained x ⊆ stableSet (profileOfScores x) := by
  classical
  exact Finset.filter_subset _ _

theorem card_stableSet {n : ℕ} (p : Profile n) : (stableSet p).card = numStableMatchings p := by
  classical
  exact (Fintype.card_subtype (IsStable p)).symm

def Comparable {n : ℕ} (p : Profile n) (A B : Matching n) : Prop :=
  (∀ i, p.manRank i (A i) ≤ p.manRank i (B i)) ∨
  (∀ i, p.manRank i (B i) ≤ p.manRank i (A i))

def pairs {n : ℕ} (s : Finset (Matching n)) (p : Profile n) (wantComparable : Bool) : ℕ := by
  classical
  exact (s.offDiag.filter fun ab ↦ if wantComparable then Comparable p ab.1 ab.2
    else ¬ Comparable p ab.1 ab.2).card

/-- Exact partition of the square: ordered pairs, with *both* comparable directions included. -/
theorem card_sq_partition {n : ℕ} (s : Finset (Matching n)) (p : Profile n) :
    s.card ^ 2 = s.card + pairs s p true + pairs s p false := by
  classical
  have h := s.offDiag.card_filter_add_card_filter_not (fun ab ↦ Comparable p ab.1 ab.2)
  have hd := Finset.card_union_of_disjoint (Finset.disjoint_diag_offDiag (s := s))
  rw [Finset.diag_union_offDiag, Finset.card_product, Finset.diag_card] at hd
  simpa only [pairs, ite_true, Bool.false_eq_true, ite_false, add_assoc, h, pow_two] using hd

def normalized (n : ℕ) (x : ScoreProfile n) : ℝ :=
  (retained x).card / expectedNumStableMatchings n
def comparableMass (n : ℕ) (x : ScoreProfile n) : ℝ :=
  pairs (stableSet (profileOfScores x)) (profileOfScores x) true / expectedNumStableMatchings n ^ 2
def incomparableMass (n : ℕ) (x : ScoreProfile n) : ℝ :=
  pairs (retained x) (profileOfScores x) false / expectedNumStableMatchings n ^ 2
def full (n : ℕ) (x : ScoreProfile n) : ℝ :=
  (numStableMatchings (profileOfScores x) : ℝ) / expectedNumStableMatchings n

theorem normalized_le_full (n : ℕ) (x : ScoreProfile n) : normalized n x ≤ full n x := by
  apply div_le_div_of_nonneg_right _ (mean_pos n).le
  exact_mod_cast (Finset.card_le_card (retained_subset x)).trans_eq (card_stableSet _)

theorem sq_le_pairs (n : ℕ) (x : ScoreProfile n) :
    normalized n x ^ 2 ≤ full n x / expectedNumStableMatchings n +
      comparableMass n x + incomparableMass n x := by
  classical
  let p := profileOfScores x
  have hcard := (Finset.card_le_card (retained_subset x)).trans_eq (card_stableSet _)
  change (retained x).card ≤ numStableMatchings p at hcard
  have hp : pairs (retained x) p true ≤ pairs (stableSet p) p true := by
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.offDiag_mono (retained_subset x))
  have h := card_sq_partition (retained x) p
  have hn : (retained x).card ^ 2 ≤ numStableMatchings p +
      pairs (stableSet p) p true + pairs (retained x) p false := by omega
  unfold normalized full comparableMass incomparableMass
  rw [div_pow, div_div, ← pow_two, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast hn

private theorem measurable_regular {n : ℕ} (A : Matching n) :
    MeasurableSet {x : ScoreProfile n | Regular x A} := by
  have hc (r : Fin n ⊕ Fin n) (j : Fin n) : Measurable (fun x : ScoreProfile n ↦ x r j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply r)
  have hu : Measurable (fun x : ScoreProfile n ↦ unitTotal x A) :=
    Finset.measurable_sum _ fun j _ ↦ hc _ _
  unfold Regular
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_le measurable_const hu).inter
    ((MeasurableSet.iInter fun i ↦ measurableSet_le (hc _ _) (measurable_const.div hu)).inter
      (MeasurableSet.iInter fun j ↦ measurableSet_le ((hc _ _).div hu) measurable_const))

theorem measurable_retained (n : ℕ) : Measurable (@retained n) := by
  classical
  apply measurable_finset_iff.mpr
  intro A
  apply measurableSet_setOfPred.mp
  simp only [retained, Finset.mem_filter, Set.ofPred_and]
  exact ((measurable_profileOfScores n) (show MeasurableSet {p | A ∈ stableSet p} from trivial)).inter
    ((measurable_regular A).inter ((measurable_profileOfScores n)
      (show MeasurableSet {p : Profile n | ((shortCycles p A (cutoff n)).card : ℝ) ≤
        3/2*Real.log (cutoff n)} from trivial)))

/-- Every statistic of the rank profile and the retained finite set is integrable. -/
private theorem statistic_integrable (n : ℕ) (f : Profile n × Finset (Matching n) → ℝ) :
    Integrable (fun x ↦ f (profileOfScores x, retained x)) (continuousScoreLaw n) :=
  Integrable.of_finite.comp_measurable ((measurable_profileOfScores n).prodMk (measurable_retained n))

/-- Expected count as a sum of *unconditional*, fixed-label probabilities. In particular,
the cap is part of the event on the right, not part of the law being conditioned on. -/
theorem integral_card_eq_sum_events {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Ω → Finset ι) (hs : Measurable s) :
    (∫ x, ((s x).card : ℝ) ∂ν) = ∑ i, ν.real {x | i ∈ s x} := by
  classical
  let E (i : ι) : Set Ω := {x | i ∈ s x}
  have he i : MeasurableSet (E i) := hs (measurableSet_mem_finset i)
  calc
    _ = ∫ x, ∑ i, (E i).indicator (1 : Ω → ℝ) x ∂ν := by
      apply integral_congr_ae (ae_of_all _ _)
      intro x
      simp [E, Set.indicator]
    _ = _ := by
      have hi (i : ι) : Integrable ((E i).indicator (1 : Ω → ℝ)) ν :=
        (integrable_const (1 : ℝ)).indicator (he i)
      rw [integral_finsetSum Finset.univ fun i _ ↦ hi i]
      simp only [integral_indicator_one (he _), E]

def incLabels {n : ℕ} (x : ScoreProfile n) : Finset (Matching n × Matching n) := by
  classical
  exact (retained x).offDiag.filter fun ab ↦ ¬ Comparable (profileOfScores x) ab.1 ab.2

theorem mem_incLabels {n : ℕ} (x : ScoreProfile n) (A B : Matching n) :
    (A,B) ∈ incLabels x ↔ A ∈ retained x ∧ B ∈ retained x ∧ A ≠ B ∧
      ¬ Comparable (profileOfScores x) A B := by
  classical
  simp [incLabels, and_assoc]

/-- The cap-removal obligation is exactly a normalized sum over deterministic ordered labels. -/
theorem incomparableMass_eq_label_sum (n : ℕ) :
    (∫ x, incomparableMass n x ∂continuousScoreLaw n) =
      (∑ ab : Matching n × Matching n, (continuousScoreLaw n).real
        {x | ab ∈ incLabels x}) / expectedNumStableMatchings n ^ 2 := by
  classical
  have hm : Measurable (@incLabels n) := by
    let g : Profile n × Finset (Matching n) → Finset (Matching n × Matching n) :=
      fun a ↦ a.2.offDiag.filter fun ab ↦ ¬ Comparable a.1 ab.1 ab.2
    exact (measurable_of_countable g).comp
      ((measurable_profileOfScores n).prodMk (measurable_retained n))
  change (∫ x, ((incLabels x).card : ℝ) / expectedNumStableMatchings n ^ 2 ∂continuousScoreLaw n) = _
  rw [integral_div, integral_card_eq_sum_events _ _ hm]

theorem expected_full (n : ℕ) : ∫ x, full n x ∂continuousScoreLaw n = 1 := by
  let f : Profile n → ℝ := fun p ↦ numStableMatchings p
  have hm := measurePreserving_profileOfScores n
  have h := integral_map (μ := continuousScoreLaw n) hm.measurable.aemeasurable (f := f)
    (measurable_of_countable f).aestronglyMeasurable
  rw [hm.map_eq] at h
  unfold full
  rw [integral_div, ← h]
  exact div_self (mean_pos n).ne'

private theorem second_of_pair_estimates
    (hdiag : Tendsto (fun n ↦ 1 / expectedNumStableMatchings n) atTop (𝓝 0))
    (hcomp : Tendsto (fun n ↦ ∫ x, comparableMass n x ∂continuousScoreLaw n) atTop (𝓝 1))
    (hinc : Tendsto (fun n ↦ ∫ x, incomparableMass n x ∂continuousScoreLaw n) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (∫ x, normalized n x ^ 2 ∂continuousScoreLaw n) ≤ 1 + δ := by
  have hz₂ n : Integrable (fun x ↦ normalized n x ^ 2) (continuousScoreLaw n) :=
    statistic_integrable n (fun a ↦ (a.2.card / expectedNumStableMatchings n : ℝ)^2)
  intro δ hδ
  have hb := (hdiag.add hcomp).add hinc
  have he := (tendsto_order.mp hb).2 (1+δ) (by linarith)
  filter_upwards [he] with n hn
  have hd : Integrable (fun x ↦ full n x / expectedNumStableMatchings n) (continuousScoreLaw n) :=
    statistic_integrable n (fun a ↦ (numStableMatchings a.1 : ℝ) / expectedNumStableMatchings n /
      expectedNumStableMatchings n)
  have hc : Integrable (comparableMass n) (continuousScoreLaw n) :=
    statistic_integrable n fun a ↦ (pairs (stableSet a.1) a.1 true : ℝ) / expectedNumStableMatchings n^2
  have hi : Integrable (incomparableMass n) (continuousScoreLaw n) :=
    statistic_integrable n fun a ↦ (pairs a.2 a.1 false : ℝ) / expectedNumStableMatchings n^2
  have hh := integral_mono (hz₂ n) ((hd.add hc).add hi) (sq_le_pairs n)
  change (∫ x, normalized n x ^ 2 ∂continuousScoreLaw n) ≤
    ∫ x, full n x / expectedNumStableMatchings n + comparableMass n x + incomparableMass n x
      ∂continuousScoreLaw n at hh
  have hd' : Integrable (fun x ↦ full n x / expectedNumStableMatchings n + comparableMass n x)
      (continuousScoreLaw n) := hd.add hc
  rw [integral_add hd' hi, integral_add hd hc, integral_div, expected_full] at hh
  exact hh.trans hn.le

private theorem int_norm (n : ℕ) : Integrable (normalized n) (continuousScoreLaw n) :=
  statistic_integrable n (fun a ↦ a.2.card / expectedNumStableMatchings n)
private theorem int_norm_sq (n : ℕ) : Integrable (fun x ↦ normalized n x ^ 2) (continuousScoreLaw n) :=
  statistic_integrable n (fun a ↦ (a.2.card / expectedNumStableMatchings n : ℝ)^2)

/-- Four estimates on named, concrete random variables suffice. None is an axiom. -/
theorem refutation_of_pair_estimates
    (hdiag : Tendsto (fun n ↦ 1 / expectedNumStableMatchings n) atTop (𝓝 0))
    (hretain : Tendsto (fun n ↦ ∫ x, normalized n x ∂continuousScoreLaw n) atTop (𝓝 1))
    (hcomp : Tendsto (fun n ↦ ∫ x, comparableMass n x ∂continuousScoreLaw n) atTop (𝓝 1))
    (hinc : Tendsto (fun n ↦ ∫ x, incomparableMass n x ∂continuousScoreLaw n) atTop (𝓝 0)) :
    ¬ Nonconcentration :=
  not_nonconcentration_of_truncated_moments measurePreserving_profileOfScores normalized_le_full
    int_norm int_norm_sq hretain (second_of_pair_estimates hdiag hcomp hinc)

/-- The same estimates imply the stronger L¹ conclusion under the original finite profile law.
The inequality 2b|z-1| ≤ (z-1)²+b² avoids any assumption on the full second moment. -/
theorem l1_concentration_of_pair_estimates
    (hdiag : Tendsto (fun n ↦ 1 / expectedNumStableMatchings n) atTop (𝓝 0))
    (hretain : Tendsto (fun n ↦ ∫ x, normalized n x ∂continuousScoreLaw n) atTop (𝓝 1))
    (hcomp : Tendsto (fun n ↦ ∫ x, comparableMass n x ∂continuousScoreLaw n) atTop (𝓝 1))
    (hinc : Tendsto (fun n ↦ ∫ x, incomparableMass n x ∂continuousScoreLaw n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p, |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|
      ∂(uniformProfile n).toMeasure) atTop (𝓝 0) := by
  have hsq := centered_tendsto int_norm int_norm_sq hretain (second_of_pair_estimates hdiag hcomp hinc)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact .of_forall fun _ ↦ hb.trans_le (integral_nonneg fun _ ↦ abs_nonneg _)
  intro b hb
  have hlow := (tendsto_order.mp hretain).1 (1-b/4) (by linarith)
  have hupp := (tendsto_order.mp hsq).2 (b^2/4) (by positivity)
  filter_upwards [hlow, hupp] with n hlo hhi
  let ν := continuousScoreLaw n
  let f : Profile n → ℝ := fun p ↦ |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|
  have hm := measurePreserving_profileOfScores n
  have hmap := integral_map (μ := ν) hm.measurable.aemeasurable (f := f)
    (measurable_of_countable f).aestronglyMeasurable
  rw [hm.map_eq] at hmap
  change (∫ p, f p ∂(uniformProfile n).toMeasure) < b
  rw [hmap]
  have hiF : Integrable (full n) ν :=
    statistic_integrable n fun a ↦ (numStableMatchings a.1 : ℝ) / expectedNumStableMatchings n
  have hiS := centered_integrable (int_norm n) (int_norm_sq n)
  have hiL : Integrable (fun x ↦ f (profileOfScores x)) ν :=
    statistic_integrable n fun a ↦ f a.1
  have hiR : Integrable (fun x ↦ full n x - normalized n x +
      ((normalized n x-1)^2 + b^2)/(2*b)) ν :=
    (hiF.sub (int_norm n)).add ((hiS.add (integrable_const (b^2))).div_const _)
  have hpt (x : ScoreProfile n) :
      f (profileOfScores x) ≤ full n x - normalized n x + ((normalized n x-1)^2+b^2)/(2*b) := by
    have htri := abs_sub_le (full n x) (normalized n x) 1
    rw [abs_of_nonneg (sub_nonneg.mpr (normalized_le_full n x))] at htri
    apply htri.trans
    apply add_le_add_right
    apply (le_div_iff₀ (by positivity : 0 < 2*b)).mpr
    nlinarith [sq_nonneg (|normalized n x-1|-b), sq_abs (normalized n x-1)]
  have bound := integral_mono hiL hiR hpt
  have hiD : Integrable (fun x ↦ full n x - normalized n x) ν := hiF.sub (int_norm n)
  have hiQ : Integrable (fun x ↦ ((normalized n x-1)^2+b^2)/(2*b)) ν :=
    (hiS.add (integrable_const (b^2))).div_const _
  rw [integral_add hiD hiQ, integral_sub hiF (int_norm n), integral_div,
    integral_add hiS (integrable_const (b^2))] at bound
  change (∫ x, f (profileOfScores x) ∂ν) ≤
    (∫ x, full n x ∂continuousScoreLaw n) - (∫ x, normalized n x ∂ν) +
      ((∫ x, (normalized n x-1)^2 ∂ν) + (∫ _, b^2 ∂ν))/(2*b) at bound
  rw [expected_full, integral_const] at bound
  simp [ν] at bound
  apply bound.trans_lt
  have hdiv : ((∫ x, (normalized n x-1)^2 ∂ν) + b^2)/(2*b) < 3*b/4 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    change (∫ x, (normalized n x-1)^2 ∂ν) < b^2/4 at hhi
    nlinarith [sq_pos_of_pos hb]
  change 1-b/4 < ∫ x, normalized n x ∂ν at hlo
  linarith

/-- Ordered, distinct comparable pairs, with the expectation taken in the original market. -/
def expectedComparablePairs (n : ℕ) : ℝ :=
  ∫ p, (pairs (stableSet p) p true : ℝ) ∂(uniformProfile n).toMeasure

theorem integral_comparableMass (n : ℕ) :
    ∫ x, comparableMass n x ∂continuousScoreLaw n =
      expectedComparablePairs n / expectedNumStableMatchings n^2 := by
  let f : Profile n → ℝ := fun p ↦ pairs (stableSet p) p true
  have hm := measurePreserving_profileOfScores n
  have h := integral_map (μ := continuousScoreLaw n) hm.measurable.aemeasurable (f := f)
    (measurable_of_countable f).aestronglyMeasurable
  rw [hm.map_eq] at h
  unfold comparableMass
  rw [integral_div, ← h]
  rfl

/-- Express the two older inputs in their original normalizations. In particular a big-O
estimate for comparable pairs cannot replace the sharp leading constant. -/
theorem normalize_literature_estimates
    (hP : Tendsto (fun n : ℕ ↦ expectedNumStableMatchings n / ((n : ℝ)*Real.log n))
      atTop (𝓝 ((Real.exp 1)⁻¹)))
    (hL : Tendsto (fun n : ℕ ↦ expectedComparablePairs n / ((n : ℝ)*Real.log n)^2)
      atTop (𝓝 (((Real.exp 1)⁻¹)^2))) :
    Tendsto (fun n ↦ 1 / expectedNumStableMatchings n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, comparableMass n x ∂continuousScoreLaw n) atTop (𝓝 1) := by
  let scale (n : ℕ) : ℝ := n * Real.log n
  have hscale : Tendsto scale atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpos : ∀ᶠ n in atTop, 0 < scale n := hscale.eventually_gt_atTop 0
  have hc : 0 < (Real.exp 1)⁻¹ := by positivity
  have hμ : Tendsto expectedNumStableMatchings atTop atTop := by
    apply (hP.pos_mul_atTop hc hscale).congr'
    filter_upwards [hpos] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  constructor
  · simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hμ)
  · have hh := hL.div (hP.pow 2) (pow_ne_zero 2 hc.ne')
    rw [div_self (pow_ne_zero 2 hc.ne')] at hh
    apply hh.congr'
    filter_upwards [hpos] with n hn
    rw [integral_comparableMass]
    change expectedComparablePairs n / (scale n)^2 / (expectedNumStableMatchings n / scale n)^2 = _
    field_simp [hn.ne', (mean_pos n).ne']

/-- Refutation in the paper's notation: two literature estimates and two cap estimates.
The incomparable term is written as a sum of ordinary (not size-biased) market probabilities. -/
theorem refutation_of_paper_inputs
    (hP : Tendsto (fun n : ℕ ↦ expectedNumStableMatchings n / ((n : ℝ)*Real.log n))
      atTop (𝓝 ((Real.exp 1)⁻¹)))
    (hL : Tendsto (fun n : ℕ ↦ expectedComparablePairs n / ((n : ℝ)*Real.log n)^2)
      atTop (𝓝 (((Real.exp 1)⁻¹)^2)))
    (hretain : Tendsto (fun n ↦ ∫ x, normalized n x ∂continuousScoreLaw n) atTop (𝓝 1))
    (hcap : Tendsto (fun n ↦ (∑ ab : Matching n × Matching n, (continuousScoreLaw n).real
      {x | ab ∈ incLabels x}) / expectedNumStableMatchings n ^ 2) atTop (𝓝 0)) :
    ¬ Nonconcentration := by
  obtain ⟨hdiag,hcomp⟩ := normalize_literature_estimates hP hL
  exact refutation_of_pair_estimates hdiag hretain hcomp
    (hcap.congr fun n ↦ (incomparableMass_eq_label_sum n).symm)

end
end StableMatchingRefutation
