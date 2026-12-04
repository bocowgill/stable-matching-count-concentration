module

public import StableMatchingRefutation.SingleMark.ScoreFacts

/-! # Exact comparable-pair reduction

Lennon, *On the Likely Number of Stable Marriages*, Chapter 3, pp. 38–41.
The sector probabilities retain dependence on the whole relative permutation.
-/

@[expose] public section

open MeasureTheory StableMarriage Finset
open scoped ENNReal

namespace StableMatchingRefutation

noncomputable section

/-- One orientation, excluding the diagonal: men weakly prefer the base matching. -/
def betterBaseEvent {n : ℕ} (B A : Matching n) : Set (Profile n) :=
  {p | IsStable p B ∧ IsStable p A ∧ B ≠ A ∧ ∀ i, p.manRank i (B i) ≤ p.manRank i (A i)}

/-- Its unconditioned probability under uniform strict preferences. -/
def betterBaseProb {n : ℕ} (B A : Matching n) : ℝ :=
  (uniformProfile n).toMeasure.real (betterBaseEvent B A)

private def forwardLabels {n : ℕ} (p : Profile n) : Finset (Matching n × Matching n) := by
  classical
  exact univ.filter fun q ↦ p ∈ betterBaseEvent q.1 q.2

private theorem forward_disjoint {n : ℕ} {p : Profile n} {A B : Matching n}
    (h : p ∈ betterBaseEvent B A) (h' : p ∈ betterBaseEvent A B) : False :=
  h.2.2.1 (Equiv.ext fun i ↦ (p.manRank i).injective ((h.2.2.2 i).antisymm (h'.2.2.2 i)))

private theorem pairs_eq_twice_forward {n : ℕ} (p : Profile n) :
    pairs (stableSet p) p true = 2 * (forwardLabels p).card := by
  classical
  let S := forwardLabels p
  let e := (Equiv.prodComm (Matching n) (Matching n)).toEmbedding
  have hmem (a b : Matching n) : (a,b) ∈ S ↔ p ∈ betterBaseEvent a b := by
    simp [S, forwardLabels]
  have hrev (a b : Matching n) : (a,b) ∈ S.map e ↔ p ∈ betterBaseEvent b a := by
    simp [S, e, forwardLabels]
  have hd : Disjoint S (S.map e) := Finset.disjoint_left.mpr fun ⟨a,b⟩ h₁ h₂ ↦
    forward_disjoint ((hmem a b).mp h₁) ((hrev a b).mp h₂)
  have heq : ((stableSet p).offDiag.filter fun q ↦ Comparable p q.1 q.2) = S ∪ S.map e := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_offDiag, stableSet, mem_univ, true_and, mem_union, hmem, hrev]
    unfold Comparable betterBaseEvent
    simp only [Set.mem_ofPred_eq]
    grind
  simp [pairs, heq, card_union_of_disjoint hd, S, two_mul]

/-- Exact directed sum: swapping ordered labels pairs the two orientations at each profile. -/
theorem expectedComparablePairs_eq_twice_betterBase (n : ℕ) :
    expectedComparablePairs n = 2 * ∑ B : Matching n, ∑ A : Matching n, betterBaseProb B A := by
  classical
  unfold expectedComparablePairs
  simp_rw [pairs_eq_twice_forward, Nat.cast_mul, Nat.cast_ofNat]
  rw [integral_const_mul, integral_card_eq_sum_events _ _ (measurable_of_countable _),
    Fintype.sum_prod_type]
  simp [betterBaseProb, forwardLabels]

/-- Express women's names relative to their partners in the base matching. -/
private def pullWomen {n : ℕ} (B : Matching n) (p : Profile n) : Profile n :=
  ⟨fun i ↦ B.trans (p.manRank i), fun j ↦ p.womanRank (B j)⟩

private def pullWomenEquiv {n : ℕ} (B : Matching n) : Profile n ≃ Profile n where
  toFun := pullWomen B
  invFun := pullWomen B.symm
  left_inv p := by cases p; simp [pullWomen, ← Equiv.trans_assoc]
  right_inv p := by cases p; simp [pullWomen, ← Equiv.trans_assoc]

private theorem stable_pullWomen {n : ℕ} (B D : Matching n) (p : Profile n) :
    IsStable (pullWomen B p) D ↔ IsStable p (B * D) := by
  have hblock (i j : Fin n) :
      IsBlockingPair (pullWomen B p) D i j ↔ IsBlockingPair p (B * D) i (B j) := by
    have h (w : Fin n) : (B * D).symm (B w) = D.symm w := by
      change D.symm (B.symm (B w)) = _
      simp
    simp [IsBlockingPair, pullWomen, Equiv.Perm.mul_apply, h]
  constructor
  · intro h i j
    simpa using (not_congr (hblock i (B.symm j))).mp (h i (B.symm j))
  · exact fun h i j ↦ (not_congr (hblock i j)).mpr (h i (B j))

private theorem mem_pullWomen {n : ℕ} (B D : Matching n) (p : Profile n) :
    pullWomen B p ∈ betterBaseEvent 1 D ↔ p ∈ betterBaseEvent B (B * D) := by
  simp only [betterBaseEvent, Set.mem_ofPred_eq, stable_pullWomen, mul_one]
  simp [pullWomen, Equiv.Perm.mul_apply, eq_comm]

/-- Exact uniform-profile symmetry. The relative permutation is not averaged here. -/
theorem betterBaseProb_mul_left {n : ℕ} (B D : Matching n) :
    betterBaseProb B (B * D) = betterBaseProb 1 D := by
  classical
  let e : betterBaseEvent B (B * D) ≃ betterBaseEvent 1 D :=
    (pullWomenEquiv B).subtypeEquiv fun {p} ↦ (mem_pullWomen B D p).symm
  have mass (s : Set (Profile n)) : (uniformProfile n).toMeasure s =
      (Fintype.card s : ℝ≥0∞) * (Fintype.card (Profile n) : ℝ≥0∞)⁻¹ := by
    conv_lhs => rw [← Set.coe_toFinset s, PMF.toMeasure_apply_finset]
    simp only [uniformProfile, PMF.fintypeUniform_apply, Finset.sum_const,
      Set.toFinset_card, nsmul_eq_mul]
  simp only [betterBaseProb, Measure.real, mass, Fintype.card_congr e]

/-- Base-label normalization contributes exactly the factorial, rather than a hypothesis. -/
theorem expectedComparablePairs_eq_factorial_relative (n : ℕ) :
    expectedComparablePairs n = 2 * (n.factorial : ℝ) * ∑ D : Matching n, betterBaseProb 1 D := by
  rw [expectedComparablePairs_eq_twice_betterBase]
  have h (B : Matching n) : (∑ A : Matching n, betterBaseProb B A) =
      ∑ D : Matching n, betterBaseProb 1 D := by
    rw [← Equiv.sum_comp (Equiv.mulLeft B) (betterBaseProb B)]
    exact Finset.sum_congr rfl fun D _ ↦ betterBaseProb_mul_left B D
  simp [h, Fintype.card_perm, mul_assoc]

/-- The explicit derangement on the moved men extends by the identity elsewhere. -/
theorem support_extend_derangement {n : ℕ} (S : Finset (Fin n)) (d : derangements S) :
    d.val.ofSubtype.support = S := by
  ext i
  by_cases hi : i ∈ S
  · simpa [Equiv.Perm.mem_support, hi, Equiv.Perm.ofSubtype_apply_of_mem d.val hi] using
      (show ((d.val ⟨i,hi⟩ : S) : Fin n) ≠ i from fun h ↦ d.property ⟨i,hi⟩ (Subtype.ext h))
  · simp [Equiv.Perm.mem_support, hi, Equiv.Perm.ofSubtype_apply_of_not_mem d.val hi]

/-- Fiber of the support map, with no cycle type discarded. -/
def derangementsOnEquivSupport {n : ℕ} (S : Finset (Fin n)) :
    derangements S ≃ {D : Matching n // D.support = S} :=
  Equiv.ofBijective (fun d ↦ ⟨d.val.ofSubtype, support_extend_derangement S d⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Equiv.Perm.ofSubtype_injective (congrArg Subtype.val h)), by
      rintro ⟨D,hD⟩
      let d := D.subtypePerm (Equiv.Perm.isInvariant_of_support_le hD.le)
      have hd : d ∈ derangements S := fun i h ↦ Equiv.Perm.mem_support.mp
        (hD ▸ i.property) (congrArg Subtype.val h)
      exact ⟨⟨d,hd⟩, Subtype.ext (Equiv.Perm.ofSubtype_subtypePerm
        (Equiv.Perm.isInvariant_of_support_le hD.le) fun i h ↦
        hD ▸ Equiv.Perm.mem_support.mpr h)⟩⟩

private theorem sum_relative_support {n : ℕ} (S : Finset (Fin n)) (f : Matching n → ℝ) :
    (∑ D ∈ univ.filter (fun D : Matching n ↦ D.support = S), f D) =
      ∑ d : derangements S, f d.val.ofSubtype := by
  classical
  rw [Finset.sum_subtype (p := fun D : Matching n ↦ D.support = S) _ (by simp)]
  exact (Equiv.sum_comp (derangementsOnEquivSupport S) (fun D ↦ f D.val)).symm

/-- Group a function vanishing at the diagonal by support size, support, and derangement. -/
theorem sum_relative_by_moved_set {n : ℕ} (f : Matching n → ℝ) (h₁ : f 1 = 0) :
    ∑ D : Matching n, f D =
      ∑ k ∈ Icc 2 n, ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ d : derangements S, f d.val.ofSubtype := by
  classical
  let U := univ.filter fun D : Matching n ↦ D ≠ 1
  have hU : ∑ D : Matching n, f D = ∑ D ∈ U, f D := by
    refine (Finset.sum_subset (filter_subset _ _) fun i _ hi ↦ ?_).symm
    have he : i = 1 := by simpa [U] using hi
    simpa [he] using h₁
  have hk (D : Matching n) (hD : D ∈ U) : D.support.card ∈ Icc 2 n :=
    mem_Icc.mpr ⟨Equiv.Perm.two_le_card_support_of_ne_one (mem_filter.mp hD).2,
      by simpa using D.support.card_le_univ⟩
  rw [hU, ← Finset.sum_fiberwise_of_maps_to hk f]
  refine sum_congr rfl fun k hk' ↦ ?_
  let V := U.filter fun D ↦ D.support.card = k
  have hS (D : Matching n) (hD : D ∈ V) : D.support ∈ (univ : Finset (Fin n)).powersetCard k :=
    mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hD).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hS f]
  refine sum_congr rfl fun S hS' ↦ ?_
  have hlen := (mem_powersetCard.mp hS').2
  have hfiber : V.filter (fun D ↦ D.support = S) =
      univ.filter (fun D : Matching n ↦ D.support = S) := by
    ext D
    simp only [V, U, mem_filter, mem_univ, true_and]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, h ▸ hlen⟩, h⟩⟩
    intro he
    have hz : D.support.card = 0 := Equiv.Perm.card_support_eq_zero.mpr he
    rw [h, hlen] at hz
    have := (mem_Icc.mp hk').1
    omega
  rw [hfiber, sum_relative_support]

@[simp] theorem betterBaseProb_self {n : ℕ} (B : Matching n) : betterBaseProb B B = 0 := by
  simp [betterBaseProb, betterBaseEvent]

/-- Lennon's exact one-orientation sector sum, before the uniform size-wise estimates.
The empty market and single-agent market contribute zero. -/
theorem expectedComparablePairs_eq_moved_derangement_sum (n : ℕ) :
    expectedComparablePairs n = 2 * (n.factorial : ℝ) *
      ∑ k ∈ Icc 2 n, ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ d : derangements S, betterBaseProb 1 d.val.ofSubtype := by
  rw [expectedComparablePairs_eq_factorial_relative,
    sum_relative_by_moved_set (betterBaseProb (n := n) 1) (betterBaseProb_self 1)]

/-- Number of (base matching, moved set, derangement) labels in one size sector.
For positive size this is Lennon's boundary case of (3.1.13). -/
theorem comparable_sector_label_count (n k : ℕ) :
    (∑ _B : Matching n, ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
      Fintype.card (derangements S)) = n.factorial * n.choose k * numDerangements k := by
  have h (S : Finset (Fin n)) (hS : S ∈ (univ : Finset (Fin n)).powersetCard k) :
      Fintype.card (derangements S) = numDerangements k := by
    rw [card_derangements_eq_numDerangements, Fintype.card_coe, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl h]
  simp [card_powersetCard, Fintype.card_perm, Nat.mul_assoc]

/-- Stability forces the opposite weak order on all women; at a changed partner it is strict. -/
theorem betterBaseEvent_womanRank {n : ℕ} {B A : Matching n} {p : Profile n}
    (hp : p ∈ betterBaseEvent B A) (j : Fin n) :
    p.womanRank j (A.symm j) ≤ p.womanRank j (B.symm j) := by
  by_contra! h
  let i := B.symm j
  have hn : A i ≠ j := by
    intro hi
    have hei : A.symm j = i := (A.symm_apply_eq.mpr hi.symm)
    exact h.ne (congrArg (p.womanRank j) hei.symm)
  have hmen : p.manRank i j < p.manRank i (A i) := by
    refine lt_of_le_of_ne ?_ (fun he ↦ hn ((p.manRank i).injective he.symm))
    simpa [i] using hp.2.2.2 i
  exact hp.2.1 i j ⟨hn, hmen, h⟩

/-- The two-score orientation in the continuous model. For moved labels the weak
inequalities become strict almost surely by injectivity of each score row. -/
def betterBaseScoreEvent {n : ℕ} (B A : Matching n) : Set (ScoreProfile n) :=
  {x | IsScoreStable x B ∧ IsScoreStable x A ∧ B ≠ A ∧
    (∀ i, x (.inl i) (B i) ≤ x (.inl i) (A i)) ∧
    ∀ j, x (.inr j) (A.symm j) ≤ x (.inr j) (B.symm j)}

/-- The exact probability in the count is the probability of both raw-score stability
conditions and the prescribed spouse-score order, with no conditioning or tie correction. -/
theorem betterBaseProb_eq_score {n : ℕ} (B A : Matching n) :
    betterBaseProb B A = (continuousScoreLaw n).real (betterBaseScoreEvent B A) := by
  unfold betterBaseProb
  rw [← (measurePreserving_profileOfScores n).measureReal_preimage
    (s := betterBaseEvent B A) MeasurableSet.of_discrete.nullMeasurableSet]
  apply MeasureTheory.measureReal_congr
  filter_upwards [ae_injective_rows n] with x hx
  have hle (r : Fin n ⊕ Fin n) (i j : Fin n) :
      rankPermutation (x r) i ≤ rankPermutation (x r) j ↔ x r i ≤ x r j := by
    simpa only [not_lt] using not_congr (rankPermutation_lt_iff (hx r) j i)
  apply propext
  change profileOfScores x ∈ betterBaseEvent B A ↔ x ∈ betterBaseScoreEvent B A
  constructor
  · intro h
    exact ⟨(isStable_profileOfScores_iff hx B).mp h.1,
      (isStable_profileOfScores_iff hx A).mp h.2.1, h.2.2.1,
      fun i ↦ (hle _ _ _).mp (h.2.2.2 i), fun j ↦ (hle _ _ _).mp (betterBaseEvent_womanRank h j)⟩
  · intro h
    exact ⟨(isStable_profileOfScores_iff hx B).mpr h.1, (isStable_profileOfScores_iff hx A).mpr h.2.1,
      h.2.2.1, fun i ↦ (hle _ _ _).mpr (h.2.2.2.1 i)⟩

/-- The unreduced label form retains the actual two matchings for score-fiber arguments. -/
theorem expectedComparablePairs_eq_score_label_sum (n : ℕ) :
    expectedComparablePairs n = 2 * ∑ B : Matching n,
      ∑ k ∈ Icc 2 n, ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ d : derangements S,
        (continuousScoreLaw n).real (betterBaseScoreEvent B (B * d.val.ofSubtype)) := by
  rw [expectedComparablePairs_eq_twice_betterBase]
  congr 1
  refine sum_congr rfl fun B _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft B) (betterBaseProb B)]
  change (∑ D : Matching n, betterBaseProb B (B * D)) = _
  rw [sum_relative_by_moved_set (fun D : Matching n ↦ betterBaseProb B (B * D)) (by simp)]
  simp only [betterBaseProb_eq_score]

/-- Uniform size-only bounds may be summed with the exact boundary-sector multiplicity.
There is no assumption that exact sector probabilities are functions of size alone. -/
theorem expectedComparablePairs_size_bounds (n : ℕ) (lo hi : ℕ → ℝ)
    (h : ∀ k ∈ Icc 2 n, ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      ∀ d : derangements S, lo k ≤ betterBaseProb 1 d.val.ofSubtype ∧
        betterBaseProb 1 d.val.ofSubtype ≤ hi k) :
    2 * (n.factorial : ℝ) * (∑ k ∈ Icc 2 n, (n.choose k : ℝ) * numDerangements k * lo k) ≤
      expectedComparablePairs n ∧
    expectedComparablePairs n ≤ 2 * (n.factorial : ℝ) *
      (∑ k ∈ Icc 2 n, (n.choose k : ℝ) * numDerangements k * hi k) := by
  have he (w : ℕ → ℝ) (k : ℕ) :
      (n.choose k : ℝ) * numDerangements k * w k =
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ _d : derangements S, w k := by
    have hcard (S : Finset (Fin n)) (hS : S ∈ (univ : Finset (Fin n)).powersetCard k) :
        (∑ _d : derangements S, w k) = numDerangements k * w k := by
      rw [sum_const, card_univ, nsmul_eq_mul, card_derangements_eq_numDerangements,
        Fintype.card_coe, (mem_powersetCard.mp hS).2]
    rw [sum_congr rfl hcard]
    simp [card_powersetCard, mul_assoc]
  rw [expectedComparablePairs_eq_moved_derangement_sum]
  simp_rw [he]
  have hnon : (0 : ℝ) ≤ 2 * n.factorial := by positivity
  exact ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun k hk ↦ sum_le_sum fun S hS ↦
    sum_le_sum fun d _ ↦ (h k hk S hS d).1) hnon,
    mul_le_mul_of_nonneg_left (sum_le_sum fun k hk ↦ sum_le_sum fun S hS ↦
    sum_le_sum fun d _ ↦ (h k hk S hS d).2) hnon⟩

end

end StableMatchingRefutation
