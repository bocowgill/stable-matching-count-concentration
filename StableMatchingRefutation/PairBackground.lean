module

public import StableMatchingRefutation.SingleMark.Fiber
public import StableMatchingRefutation.SingleMark.Cycles
import all StableMatchingRefutation.SingleMark.Cycles
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Lower tail of the common-label short-cycle count

For independent successor rows, a lower bound on off-diagonal atoms suffices.
The finite labeling estimates are adapted from the private LennonPittel development.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace StableMatchingRefutation
namespace PairBackgroundAux

section Measures

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

private theorem iid_two_marginal (μ : Measure α) [IsProbabilityMeasure μ]
    {i j : ι} (hij : i ≠ j) {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (Measure.pi (fun _ : ι ↦ μ)) {x | x i ∈ A ∧ x j ∈ B} = μ A * μ B := by
  have h : iIndepFun (fun i (x : ι → α) ↦ x i) (Measure.pi (fun _ : ι ↦ μ)) :=
    iIndepFun_pi (X := fun _ : ι ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have hp := (h.indepFun hij).measure_inter_preimage_eq_mul A B hA hB
  exact hp.trans (congrArg₂ (· * ·)
    ((measurePreserving_eval (fun _ : ι ↦ μ) i).measure_preimage hA.nullMeasurableSet)
    ((measurePreserving_eval (fun _ : ι ↦ μ) j).measure_preimage hB.nullMeasurableSet))

variable [Fintype α] [DiscreteMeasurableSpace α]

/-- The probability of a forbidden arc is bounded by the average forbidden target mass. -/
theorem iid_forbiddenArc_measure_le (μ : Measure α) [IsProbabilityMeasure μ]
    {i j : ι} (hij : i ≠ j) (F : α → Set α) :
    (Measure.pi (fun _ : ι ↦ μ)) {x | x j ∈ F (x i)} ≤
      ∑ a, μ {a} * μ (F a) := by
  have he : {x : ι → α | x j ∈ F (x i)} =
      ⋃ a : α, {x : ι → α | x i = a ∧ x j ∈ F a} := by
    ext x
    simp
  rw [he]
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  exact (iid_two_marginal μ hij (A := {a}) MeasurableSet.of_discrete
    (B := F a) MeasurableSet.of_discrete).le

/-- The chance of a collision is at most one collision probability per unordered position pair. -/
theorem iid_labelCollision_measure_le (μ : Measure α) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : ι ↦ μ)) {x | ¬ Function.Injective x} ≤
      ((Fintype.card ι).choose 2 : ℝ≥0∞) * ∑ a, (μ {a}) ^ 2 := by
  classical
  let pairs := (Finset.univ : Finset ι).powersetCard 2
  let C (s : ↥pairs) : Set (ι → α) := {x | ¬ Set.InjOn x (s.val : Set ι)}
  have hsub : {x | ¬ Function.Injective x} ⊆ ⋃ s, C s := by
    intro x hx
    obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hx
    have hm : {i, j} ∈ pairs :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩
    refine Set.mem_iUnion.mpr ⟨⟨{i, j}, hm⟩, ?_⟩
    change ¬ Set.InjOn x (↑({i, j} : Finset ι))
    rw [Finset.coe_pair, Set.injOn_pair]
    exact fun h ↦ hij (h heq)
  calc
    _ ≤ ∑ s, (Measure.pi (fun _ : ι ↦ μ)) (C s) :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : ↥pairs, ∑ a, (μ {a}) ^ 2 := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      obtain ⟨i, j, hij, hs⟩ :=
        Finset.card_eq_two.mp (Finset.mem_powersetCard.mp s.property).2
      have he : C s = {x : ι → α | x j ∈ ({x i} : Set α)} := by
        ext x
        simp [C, hs, hij, eq_comm]
      rw [he]
      simpa only [pow_two] using iid_forbiddenArc_measure_le μ hij (fun a ↦ {a})
    _ = _ := by simp [pairs, Finset.card_powersetCard, nsmul_eq_mul]

/-- A labeling is good if labels are distinct, avoid the pivot, and use no forbidden arcs. -/
def iidLabelGood (A : Set α) (F : α → Set α) (e : ι → ι) : Set (ι → α) :=
  {x | Function.Injective x ∧ (∀ i, x i ∉ A) ∧ ∀ i, x (e i) ∉ F (x i)}

/-- For independent labels, the losses from collisions, the pivot, and forbidden arcs add. -/
theorem iidLabelGood_measure_lower (μ : Measure α) [IsProbabilityMeasure μ]
    (A : Set α) (F : α → Set α) (e : ι → ι) (he : ∀ i, e i ≠ i)
    (η : ℝ≥0∞) (hη : ∀ a, μ (F a) ≤ η) :
    1 - (((Fintype.card ι).choose 2 : ℝ≥0∞) * (∑ a, (μ {a}) ^ 2) +
        (Fintype.card ι : ℝ≥0∞) * μ A + (Fintype.card ι : ℝ≥0∞) * η) ≤
      (Measure.pi (fun _ : ι ↦ μ)) (iidLabelGood A F e) := by
  classical
  let ν := Measure.pi (fun _ : ι ↦ μ)
  let C : Set (ι → α) := {x | ¬ Function.Injective x}
  let P : Set (ι → α) := ⋃ i, {x | x i ∈ A}
  let M : Set (ι → α) := ⋃ i, {x | x (e i) ∈ F (x i)}
  have hbad : (iidLabelGood A F e)ᶜ = C ∪ P ∪ M := by
    ext x
    simp only [iidLabelGood, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, C, P, M,
      Set.mem_iUnion, not_and_or, not_forall, not_not, or_assoc]
  have hP : ν P ≤ (Fintype.card ι : ℝ≥0∞) * μ A := by
    calc
      _ ≤ ∑ i : ι, ν {x | x i ∈ A} := measure_iUnion_fintype_le _ _
      _ = ∑ _ : ι, μ A := Finset.sum_congr rfl fun i _ ↦
        (measurePreserving_eval (fun _ : ι ↦ μ) i).measure_preimage
          MeasurableSet.of_discrete.nullMeasurableSet
      _ = _ := by simp [nsmul_eq_mul]
  have hM : ν M ≤ (Fintype.card ι : ℝ≥0∞) * η := by
    calc
      _ ≤ ∑ i : ι, ν {x | x (e i) ∈ F (x i)} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : ι, η := by
        refine Finset.sum_le_sum fun i _ ↦
          (iid_forbiddenArc_measure_le μ (he i).symm F).trans ?_
        calc
          _ ≤ ∑ a, μ {a} * η := Finset.sum_le_sum fun a _ ↦ mul_le_mul_right (hη a) _
          _ = _ := by rw [← Finset.sum_mul]; simp
      _ = _ := by simp [nsmul_eq_mul]
  have hcomp : ν (iidLabelGood A F e) = 1 - ν (iidLabelGood A F e)ᶜ := by
    rw [← (measure_univ : ν univ = 1), ← measure_compl
      MeasurableSet.of_discrete (measure_ne_top ν _), compl_compl]
  rw [← show ν (iidLabelGood A F e) = _ from rfl, hcomp, hbad]
  apply tsub_le_tsub_left
  exact (measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add (iid_labelCollision_measure_le μ) hP)) hM)

omit [Fintype α] in
private theorem iidLabelFinset_measure_eq_sum (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Finset (ι → α)) :
    (Measure.pi (fun _ : ι ↦ μ)) (S : Set (ι → α)) = ∑ x ∈ S, ∏ i, μ {x i} := by
  rw [← sum_measure_singleton]
  simp only [Measure.pi_singleton]

end Measures

open scoped Classical in
/-- The good-label lower bound as a finite sum of products of label weights. -/
theorem iidLabelGood_sum_weights_lower {ι α : Type*} [Fintype ι] [Fintype α]
    (r : α → ℝ≥0∞) (hr : ∑ a, r a = 1) (A : Finset α) (F : α → Finset α)
    (e : ι → ι) (he : ∀ i, e i ≠ i) (η : ℝ≥0∞)
    (hη : ∀ a, ∑ b ∈ F a, r b ≤ η) :
    1 - (((Fintype.card ι).choose 2 : ℝ≥0∞) * (∑ a, (r a) ^ 2) +
        (Fintype.card ι : ℝ≥0∞) * (∑ a ∈ A, r a) + (Fintype.card ι : ℝ≥0∞) * η) ≤
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ iidLabelGood (A : Set α) (fun a ↦ ↑(F a)) e),
        ∏ i, r (x i) := by
  classical
  let : MeasurableSpace α := ⊤
  let : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let μ := (PMF.ofFintype r hr).toMeasure
  let G := iidLabelGood (A : Set α) (fun a ↦ ↑(F a)) e
  let S := Finset.univ.filter (fun x ↦ x ∈ G)
  have hS : (S : Set (ι → α)) = G := by simp [S]
  have hmass (s : Finset α) : μ (s : Set α) = ∑ a ∈ s, r a :=
    (PMF.ofFintype r hr).toMeasure_apply_finset s
  have hatom (a : α) : μ {a} = r a :=
    (PMF.ofFintype r hr).toMeasure_apply_singleton a MeasurableSet.of_discrete
  have hg := iidLabelGood_measure_lower μ (A : Set α) (fun a ↦ ↑(F a)) e he η
    (fun a ↦ (hmass (F a)).symm ▸ hη a)
  change _ ≤ (Measure.pi (fun _ : ι ↦ μ)) G at hg
  rw [← hS, iidLabelFinset_measure_eq_sum μ S, hmass A] at hg
  simpa only [hatom] using hg



end PairBackgroundAux
open PairBackgroundAux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A union bound for repeated labels and for labels outside the common set. -/
public noncomputable def commonForwardLabelLoss (C : Finset ι) (p : ι → ℝ) (k : ℕ) : ℝ :=
  (k.choose 2 : ℝ) * (∑ i, (p i) ^ 2) + (k : ℝ) * ∑ i ∈ Cᶜ, p i

/-- A maximum label weight controls collisions and the total omitted weight. -/
public theorem commonForwardLabelLoss_le_of_weight_le (C : Finset ι) (p : ι → ℝ) (k : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) {q : ℝ} (hq : ∀ i, p i ≤ q) :
    commonForwardLabelLoss C p k ≤ ((k.choose 2 : ℝ) + k * (Cᶜ.card : ℝ)) * q := by
  have hsq : (∑ i, (p i) ^ 2) ≤ q := by
    calc
      _ ≤ ∑ i, p i * q := Finset.sum_le_sum fun i _ ↦ by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hq i) (hp i)
      _ = _ := by rw [← Finset.sum_mul, hp₁, one_mul]
  have hC : (∑ i ∈ Cᶜ, p i) ≤ (Cᶜ.card : ℝ) * q := by
    calc
      _ ≤ ∑ _i ∈ Cᶜ, q := Finset.sum_le_sum fun i _ ↦ hq i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  unfold commonForwardLabelLoss
  calc
    _ ≤ (k.choose 2 : ℝ) * q + (k : ℝ) * ((Cᶜ.card : ℝ) * q) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _))
    _ = _ := by ring

/-- The reference weight of common length-`k` cycles is between the
good-label fraction divided by `k` and `1 / k`. -/
public theorem commonForwardCycleReferenceWeight_bounds (C : Finset ι) {k : ℕ} (hk : 2 ≤ k)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    (1 - commonForwardLabelLoss C p k) / (k : ℝ) ≤
      (∑ σ ∈ commonForwardCycles C {k}, ∏ i ∈ σ.support, p i) ∧
      (∑ σ ∈ commonForwardCycles C {k}, ∏ i ∈ σ.support, p i) ≤ 1 / (k : ℝ) := by
  classical
  let r (i : ι) := ENNReal.ofReal (p i)
  let E : ℝ := ∑ s ∈ C.powersetCard k, ∏ i ∈ s, p i
  let B := ∑ x ∈ injectiveCommonLabels C k, ∏ i, r (x i)
  have hr : ∑ i, r i = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i), hp₁, ENNReal.ofReal_one]
  have hB : B = ENNReal.ofReal ((k.factorial : ℝ) * E) := by
    rw [show B = _ from sum_injectiveCommonLabels_eq C k r, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
    congr 1
    unfold E
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hp i)]
    exact Finset.sum_congr rfl fun s _ ↦
      (ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hp i)).symm
  have hlow : ENNReal.ofReal (1 - commonForwardLabelLoss C p k) ≤ B := by
    -- With no forbidden arcs, only the exclusions and collisions matter.
    -- Use a fixed-point-free cyclic successor to apply the label bound.
    let : NeZero k := ⟨by omega⟩
    have hne : (1 : Fin k) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < k by omega)] at hv
      omega
    let e : Fin k → Fin k := fun i ↦ i + 1
    have he (i : Fin k) : e i ≠ i := by
      change i + 1 ≠ i
      intro hi
      have h := add_left_cancel (b := (1 : Fin k)) (c := 0) (hi.trans (add_zero i).symm)
      exact hne h
    have h := iidLabelGood_sum_weights_lower r hr Cᶜ (fun _ ↦ ∅) e he 0
      (fun _ ↦ by simp)
    simp only [Fintype.card_fin, mul_zero, add_zero] at h
    have hnonneg : 0 ≤ commonForwardLabelLoss C p k := add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hp i))
    have hcast : ENNReal.ofReal (commonForwardLabelLoss C p k) =
        (k.choose 2 : ℝ≥0∞) * (∑ i, (r i) ^ 2) + (k : ℝ≥0∞) * ∑ i ∈ Cᶜ, r i := by
      rw [commonForwardLabelLoss, ENNReal.ofReal_add (by positivity)
          (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hp i)),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg (p i)),
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i)]
      simp only [r, ENNReal.ofReal_pow (hp _)]
    rw [ENNReal.ofReal_sub _ hnonneg, ENNReal.ofReal_one, hcast]
    refine h.trans_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext x
    simp [iidLabelGood, mem_injectiveCommonLabels]
  have hup : B ≤ 1 := by
    calc
      B ≤ ∑ x : Fin k → ι, ∏ i, r (x i) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 1 := by rw [← Fintype.prod_sum]; simp [hr]
  have hE0 : 0 ≤ (k.factorial : ℝ) * E :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      Finset.prod_nonneg fun i _ ↦ hp i)
  have hlow' := (ENNReal.ofReal_le_ofReal_iff hE0).mp (hB ▸ hlow)
  have hup' : (k.factorial : ℝ) * E ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    simpa only [← hB, ENNReal.ofReal_one] using hup
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hf : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (show k ≠ 0 by omega)
  rw [sum_commonForwardCycles_singleton C hk p]
  change (1 - commonForwardLabelLoss C p k) / (k : ℝ) ≤
    ((k - 1).factorial : ℝ) * E ∧ ((k - 1).factorial : ℝ) * E ≤ 1 / (k : ℝ)
  constructor
  · apply (div_le_iff₀ hk0).mpr
    calc
      _ ≤ (k.factorial : ℝ) * E := hlow'
      _ = _ := by rw [← hf]; ring
  · apply (le_div_iff₀ hk0).mpr
    calc
      _ = (k.factorial : ℝ) * E := by rw [← hf]; ring
      _ ≤ _ := hup'


/-- Upper bounds on the collision and missing-label mass at length `L` also apply below it. -/
public theorem commonForwardLabelLoss_mono (C : Finset ι) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Monotone (commonForwardLabelLoss C p) := by
  intro a b hab
  unfold commonForwardLabelLoss
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 hab)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (Finset.sum_nonneg fun i _ ↦ hp i))

variable [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]

/-- Independence turns the one-sided comparison of successor probabilities into a
one-sided estimate for the expected count at each length. -/
public theorem pairBackground_lengthMean_ge (ν : ι → Measure (Option ι))
    [∀ i, IsProbabilityMeasure (ν i)] (C : Finset ι) {k : ℕ} (hk : 2 ≤ k)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {δ : ℝ} (hδ : δ ≤ 1)
    (harc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → (1 - δ) * p j ≤ (ν i).real {some j}) :
    (1 - δ)^k * ((1 - commonForwardLabelLoss C p k) / k) ≤
      ∫ f, (realizedForwardCycleCount (commonForwardCycles C {k}) f : ℝ) ∂Measure.pi ν := by
  classical
  rw [integral_realizedForwardCycleCount]
  calc
    _ ≤ (1 - δ)^k * ∑ σ ∈ commonForwardCycles C {k}, ∏ i ∈ σ.support, p i :=
      mul_le_mul_of_nonneg_left (commonForwardCycleReferenceWeight_bounds C hk p hp hs).1
        (pow_nonneg (sub_nonneg.mpr hδ) _)
    _ = _ := Finset.mul_sum ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro σ hσ
      obtain ⟨hc, hC, hlen⟩ := mem_commonForwardCycles.mp hσ
      rw [measureReal_forwardCycleEvent ν hc, ← Finset.mem_singleton.mp hlen,
        ← σ.prod_comp σ.support p (fun _ hi ↦ Equiv.Perm.mem_support.mpr hi),
        ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (sub_nonneg.mpr hδ) (hp _))
        (fun i hi ↦ harc i (hC hi) (σ i) (hC (Equiv.Perm.apply_mem_support.mpr hi))
          (Equiv.Perm.mem_support.mp hi).symm)

/-- A lower arc bound alone gives the paper's mean lower bound. -/
public theorem pairBackground_cycleMean_ge (ν : ι → Measure (Option ι))
    [∀ i, IsProbabilityMeasure (ν i)] (C : Finset ι) {L : ℕ} (hL : 2 ≤ L)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {δ : ℝ} (hδ : δ ∈ Icc 0 1)
    (harc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → (1 - δ) * p j ≤ (ν i).real {some j})
    (harcLoss : (L : ℝ) * δ ≤ 1 / 100) (hlabelLoss : commonForwardLabelLoss C p L ≤ 1 / 100)
    (hlog : 100 ≤ Real.log L) :
    19/20 * Real.log L ≤ ∫ f, (commonForwardCycleCount C L f : ℝ) ∂Measure.pi ν := by
  have hsum : Real.log L - 1 ≤ ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / k := by
    have h₁ : 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have he : (Finset.Icc 1 L).erase 1 = Finset.Icc 2 L := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    have hh := log_add_one_le_harmonic L
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
    rw [← Finset.sum_erase_add (Finset.Icc 1 L) (fun j ↦ (j : ℝ)⁻¹) h₁, he,
      Nat.cast_one, inv_one] at hh
    have hl : Real.log L ≤ Real.log ((L + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ L)
    simp only [one_div]
    linarith only [hh, hl]
  rw [integral_commonForwardCycleCount_eq_sum_lengths]
  calc
    _ ≤ (99/100 * (99/100)) * (Real.log L - 1) := by linarith only [hlog]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := Finset.mul_sum ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk₂, hkL⟩ := Finset.mem_Icc.mp hk
      have hpow : (99/100 : ℝ) ≤ (1-δ)^k := by
        have h := one_add_mul_le_pow (a := -δ) (by linarith only [hδ.2]) k
        simp only [← sub_eq_add_neg, mul_neg] at h
        have hk' := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ L by exact_mod_cast hkL) hδ.1
        linarith only [h, hk', harcLoss]
      have hmass := (commonForwardLabelLoss_mono C p hp hkL).trans hlabelLoss
      refine le_trans ?_ (pairBackground_lengthMean_ge ν C hk₂ p hp hs hδ.2 harc)
      rw [mul_assoc, mul_one_div]
      exact mul_le_mul hpow (div_le_div_of_nonneg_right (by linarith only [hmass])
        (Nat.cast_nonneg _)) (by positivity) (pow_nonneg (sub_nonneg.mpr hδ.2) _)

/-- Chebyshev using the actual mean, so no upper bound on any row atom is needed. -/
public theorem pairBackground_cycleTail_le (ν : ι → Measure (Option ι))
    [∀ i, IsProbabilityMeasure (ν i)] (C : Finset ι) {L : ℕ} (hL : 2 ≤ L)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {δ : ℝ} (hδ : δ ∈ Icc 0 1)
    (harc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → (1 - δ) * p j ≤ (ν i).real {some j})
    (harcLoss : (L : ℝ) * δ ≤ 1 / 100) (hlabelLoss : commonForwardLabelLoss C p L ≤ 1 / 100)
    (hlog : 100 ≤ Real.log L) :
    (Measure.pi ν) {f | (commonForwardCycleCount C L f : ℝ) < 9/10 * Real.log L} ≤
      ENNReal.ofReal (380 / Real.log L) := by
  let S := commonForwardCycles C (Finset.Icc 2 L)
  let X (f : ι → Option ι) := (realizedForwardCycleCount S f : ℝ)
  let m := ∫ f, X f ∂Measure.pi ν
  have hm : 19/20 * Real.log L ≤ m :=
    pairBackground_cycleMean_ge ν C hL p hp hs hδ harc harcLoss hlabelLoss hlog
  have hl : 0 < Real.log L := by linarith only [hlog]
  have hmpos : 0 < m := by linarith only [hl, hm]
  have sub : {f | X f < 9/10 * Real.log L} ⊆ {f | m / 19 ≤ |X f - m|} := by
    intro f hf
    change X f < 9/10 * Real.log L at hf
    change m / 19 ≤ |X f - m|
    rw [abs_sub_comm]
    exact le_trans (by linarith only [hf, hm]) (le_abs_self _)
  have hv : Var[X; Measure.pi ν] ≤ m := variance_realizedForwardCycleCount_le ν S
    (fun σ hσ ↦ (mem_commonForwardCycles.mp hσ).1)
  refine (measure_mono sub).trans ((meas_ge_le_variance_div_sq
    (realizedForwardCycleCount_memLp (Measure.pi ν) S) (show 0 < m/19 by positivity)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  calc
    _ ≤ m / (m/19)^2 := div_le_div_of_nonneg_right hv (sq_nonneg _)
    _ = 361 / m := by field_simp; ring
    _ ≤ _ := (div_le_div_iff₀ hmpos hl).mpr (by linarith only [hm])

/-- The background estimate specialized to the paper's actual cutoff and regular-size range.
The omitted label count bound follows by adding the two size bounds. -/
public theorem eventually_pairBackground_cycleTail :
    ∀ᶠ n : ℕ in atTop, ∀ [MeasurableSpace (Option (Fin n))]
      [MeasurableSingletonClass (Option (Fin n))] (ν : Fin n → Measure (Option (Fin n)))
      [∀ i, IsProbabilityMeasure (ν i)] (C : Finset (Fin n)) (p : Fin n → ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      (∀ i, p i ≤ 12 * logSize n / n) →
      (Cᶜ.card : ℝ) ≤ 2 * n / logSize n ^ 6 →
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j →
        (1 - (16 / logSize n ^ 3 + 1 / logSize n ^ 4)) * p j ≤ (ν i).real {some j}) →
      (Measure.pi ν) {f | (commonForwardCycleCount C (cutoff n) f : ℝ) <
        9/10 * Real.log (cutoff n)} ≤ ENNReal.ofReal (380 / Real.log (cutoff n)) := by
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hc
  have h3 : Tendsto (fun n : ℕ ↦ Real.log n ^ 3 / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (s := 1) 3 (by norm_num)).tendsto_div_nhds_zero.comp hc
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 100,
    tendsto_cutoff_atTop.eventually_ge_atTop 2,
    (hlog.comp tendsto_cutoff_atTop).eventually_ge_atTop 100,
    h3.eventually_le_const (show (0 : ℝ) < 1/2400 by norm_num)] with n hn ht hL hlogL h3n
  intro _ _ ν _ C p hp hs hmax hcard harc
  let t := logSize n
  have ht100 : 100 ≤ t := ht
  have ht0 : 0 < t := by linarith only [ht100]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hLt : (cutoff n : ℝ) ≤ t := Nat.floor_le ht0.le
  have ht2 : (100 : ℝ)^2 ≤ t^2 := pow_le_pow_left₀ (by norm_num) ht100 2
  have ht3 : (100 : ℝ)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht100 3
  have ht4 : (100 : ℝ)^4 ≤ t^4 := pow_le_pow_left₀ (by norm_num) ht100 4
  let δ := 16/t^3 + 1/t^4
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have ha : (cutoff n : ℝ) * δ ≤ 1/100 := by
    calc
      _ ≤ t * δ := mul_le_mul_of_nonneg_right hLt hδ0
      _ = 16/t^2 + 1/t^3 := by dsimp [δ]; field_simp
      _ ≤ 16/(100:ℝ)^2 + 1/(100:ℝ)^3 :=
        add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht2)
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht3)
      _ ≤ _ := by norm_num
  have hδ : δ ≤ 1 := by
    have h := le_mul_of_one_le_left hδ0 (show 1 ≤ (cutoff n : ℝ) by
      exact_mod_cast (show 1 ≤ cutoff n by omega))
    linarith only [h, ha]
  apply pairBackground_cycleTail_le ν C hL p hp hs ⟨hδ0, hδ⟩ harc ha _ hlogL
  have hq : 0 ≤ 12*t/n := by positivity
  have hchoose : ((cutoff n).choose 2 : ℝ) ≤ t^2 := by
    calc
      _ ≤ (cutoff n : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow (cutoff n) 2
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hLt 2
  calc
    _ ≤ (((cutoff n).choose 2 : ℝ) + (cutoff n : ℝ) * (Cᶜ.card : ℝ)) * (12*t/n) :=
      commonForwardLabelLoss_le_of_weight_le C p _ hp hs hmax
    _ ≤ (t^2 + t*(2*n/t^6)) * (12*t/n) :=
      mul_le_mul_of_nonneg_right (add_le_add hchoose
        (mul_le_mul hLt hcard (Nat.cast_nonneg _) ht0.le)) hq
    _ = 12*(t^3/n) + 24/t^4 := by field_simp; ring
    _ ≤ 12*(1/2400) + 24/(100:ℝ)^4 :=
      add_le_add (mul_le_mul_of_nonneg_left h3n (by norm_num))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht4)
    _ ≤ _ := by norm_num

end StableMatchingRefutation
