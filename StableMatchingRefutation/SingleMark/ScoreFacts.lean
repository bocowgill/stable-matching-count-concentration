module

public import StableMatchingRefutation.Marking

/-! # Score stability, spouse scores, and rank successors

Score and cycle arguments adapted from the private LennonPittel development at 74c5030b. -/

@[expose] public section
open Function Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped Topology BigOperators ENNReal
namespace StableMatchingRefutation
/-- A blocking pair when smaller real scores mean a better partner. -/
def IsScoreBlockingPair {n : ℕ} (x : ScoreProfile n) (μ : StableMarriage.Matching n)
    (m w : Fin n) : Prop :=
  μ m ≠ w ∧ x (.inl m) w < x (.inl m) (μ m) ∧ x (.inr w) m < x (.inr w) (μ.symm w)

/-- A matching is score-stable when no pair strictly prefers each other to their partners. -/
def IsScoreStable {n : ℕ} (x : ScoreProfile n) (μ : StableMarriage.Matching n) : Prop :=
  ∀ m w, ¬ IsScoreBlockingPair x μ m w

/-- Strict score comparisons give exactly the same blocking pairs as the induced ranks. -/
theorem isBlockingPair_profileOfScores_iff {n : ℕ} {x : ScoreProfile n}
    (hx : ∀ r, Injective (x r)) (μ : StableMarriage.Matching n) (m w : Fin n) :
    StableMarriage.IsBlockingPair (profileOfScores x) μ m w ↔ IsScoreBlockingPair x μ m w := by
  simp only [StableMarriage.IsBlockingPair, profileOfScores, IsScoreBlockingPair,
    rankPermutation_lt_iff (hx (.inl m)), rankPermutation_lt_iff (hx (.inr w))]

/-- For a score profile without ties in any row, stability is unchanged by taking ranks. -/
theorem isStable_profileOfScores_iff {n : ℕ} {x : ScoreProfile n}
    (hx : ∀ r, Injective (x r)) (μ : StableMarriage.Matching n) :
    StableMarriage.IsStable (profileOfScores x) μ ↔ IsScoreStable x μ := by
  simp only [StableMarriage.IsStable, IsScoreStable, isBlockingPair_profileOfScores_iff hx]

/-- For a fixed matching, score stability is a measurable event even on tied rows. -/
theorem measurableSet_isScoreStable {n : ℕ} (μ : StableMarriage.Matching n) :
    MeasurableSet {x : ScoreProfile n | IsScoreStable x μ} := by
  have hcell (r : Fin n ⊕ Fin n) (a : Fin n) : Measurable (fun x : ScoreProfile n ↦ x r a) :=
    (measurable_pi_apply a).comp (measurable_pi_apply r)
  unfold IsScoreStable
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun m ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun w ↦ ?_
  by_cases h : μ m = w
  · simp [IsScoreBlockingPair, h]
  · exact ((measurableSet_lt (hcell (.inl m) w) (hcell (.inl m) (μ m))).inter
      (measurableSet_lt (hcell (.inr w) m) (hcell (.inr w) (μ.symm w)))).compl.congr
        (Set.ext fun x ↦ by simp [IsScoreBlockingPair, h])

variable {n : ℕ}

/-- A woman is eligible as a successor if she is below the man's current partner
in his list and strictly prefers him to her current partner. -/
def IsEligibleSuccessor (p : Profile n) (μ : Matching n) (m w : Fin n) : Prop :=
  p.manRank m (μ m) < p.manRank m w ∧ p.womanRank w m < p.womanRank w (μ.symm w)

/-- The successor is the eligible woman with the smallest rank in the man's list. -/
structure IsSuccessor (p : Profile n) (μ : Matching n) (m w : Fin n) : Prop where
  eligible : IsEligibleSuccessor p μ m w
  min_rank : ∀ w', IsEligibleSuccessor p μ m w' → p.manRank m w ≤ p.manRank m w'
variable {p : Profile n} {μ : Matching n}
/-- There is at most one successor, since every woman's rank in a man's list is distinct. -/
theorem IsSuccessor.unique {m w w' : Fin n}
    (h : IsSuccessor p μ m w) (h' : IsSuccessor p μ m w') : w = w' :=
  (p.manRank m).injective <| le_antisymm (h.min_rank w' h'.eligible) (h'.min_rank w h.eligible)

/-- The score that a man gives to his partner under the matching. -/
def maleSpouseScore (x : ScoreProfile n) (μ : Matching n) (i : Fin n) : ℝ :=
  x (.inl i) (μ i)

/-- The score that a woman gives to her partner under the matching. -/
def femaleSpouseScore (x : ScoreProfile n) (μ : Matching n) (j : Fin n) : ℝ :=
  x (.inr j) (μ.symm j)

/-- The sum of the women's spouse scores. -/
def femaleSpouseTotal (x : ScoreProfile n) (μ : Matching n) : ℝ :=
  ∑ j, femaleSpouseScore x μ j

/-- The three cutoffs used in the fixed-matching score bound. -/
def GoodSpouseScores (x : ScoreProfile n) (μ : Matching n) : Prop :=
  2 ≤ femaleSpouseTotal x μ ∧
    (∀ j, femaleSpouseScore x μ j / femaleSpouseTotal x μ ≤ 12 * Real.log n / n) ∧
    (∀ i, maleSpouseScore x μ i ≤ 8 * Real.log n / (femaleSpouseTotal x μ - 1))

private theorem measurable_scoreCoordinate (r : Fin n ⊕ Fin n) (i : Fin n) :
    Measurable (fun x : ScoreProfile n ↦ x r i) :=
  (measurable_pi_apply i).comp (measurable_pi_apply r)

theorem measurable_maleSpouseScore (μ : Matching n) (i : Fin n) :
    Measurable (fun x : ScoreProfile n ↦ maleSpouseScore x μ i) :=
  measurable_scoreCoordinate (.inl i) (μ i)

theorem measurable_femaleSpouseScore (μ : Matching n) (j : Fin n) :
    Measurable (fun x : ScoreProfile n ↦ femaleSpouseScore x μ j) :=
  measurable_scoreCoordinate (.inr j) (μ.symm j)

theorem measurable_femaleSpouseTotal (μ : Matching n) :
    Measurable (fun x : ScoreProfile n ↦ femaleSpouseTotal x μ) :=
  Finset.measurable_sum _ (fun j _ ↦ measurable_femaleSpouseScore μ j)

theorem measurableSet_goodSpouseScores (μ : Matching n) :
    MeasurableSet {x : ScoreProfile n | GoodSpouseScores x μ} := by
  unfold GoodSpouseScores
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_le measurable_const (measurable_femaleSpouseTotal μ)).inter
    ((MeasurableSet.iInter fun j ↦ measurableSet_le
      ((measurable_femaleSpouseScore μ j).div (measurable_femaleSpouseTotal μ))
      measurable_const).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_maleSpouseScore μ i)
        (measurable_const.div ((measurable_femaleSpouseTotal μ).sub measurable_const))))

theorem ae_unitOpen_scores (n : ℕ) :
    ∀ᵐ x ∂continuousScoreLaw n, ∀ r i, x r i ∈ Ioo (0 : ℝ) 1 := by
  have hopen : ∀ᵐ t ∂unitScoreLaw, t ∈ Ioo (0 : ℝ) 1 := by
    rw [unitScoreLaw, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  exact ae_all_iff.2 fun r ↦ ae_all_iff.2 fun i ↦
    (Measure.tendsto_eval_ae_ae (i := r)
      (μ := fun _ : Fin n ⊕ Fin n ↦ Measure.pi fun _ : Fin n ↦ unitScoreLaw)).eventually
      ((Measure.tendsto_eval_ae_ae (i := i) (μ := fun _ : Fin n ↦ unitScoreLaw)).eventually hopen)

end StableMatchingRefutation
