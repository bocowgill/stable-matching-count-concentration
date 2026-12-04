module

public import Mathlib
public import FormalConjecturesForMathlib.Combinatorics.StableMarriage

/-!
# Recovering the lower tail of the full count from a truncated second moment

The truncation may use continuous scores, not just preference ranks. Its underlying law is
therefore allowed to differ from the finite uniform profile law.
-/

@[expose] public section

open Filter MeasureTheory StableMarriage
open scoped Topology

namespace StableMatchingRefutation

/-- This is the proposition (not the admitted theorem) in the private FC statement. -/
def Nonconcentration : Prop :=
  ∃ a p : ℝ, a ∈ Set.Ioo 0 1 ∧ p ∈ Set.Ioo 0 1 ∧
    ∀ᶠ n : ℕ in atTop, p ≤ (uniformProfile n).toMeasure.real
      {ω | (numStableMatchings ω : ℝ) ≤ (1 - a) * expectedNumStableMatchings n}

/-- Even without a general stable-existence theorem the mean is strictly positive: the
profile in which every agent ranks the opposite side by its index has a stable identity match. -/
theorem mean_pos (n : ℕ) : 0 < expectedNumStableMatchings n := by
  classical
  let ω : Profile n := ⟨fun _ ↦ Equiv.refl _, fun _ ↦ Equiv.refl _⟩
  have hs : IsStable ω (Equiv.refl _) := fun i j h ↦ (lt_asymm h.2.1 h.2.2)
  have hc : 0 < numStableMatchings ω :=
    Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _, hs⟩⟩
  have hw : 0 < ((uniformProfile n) ω).toReal := by
    simp [uniformProfile, PMF.fintypeUniform_apply, Fintype.card_pos]
  rw [expectedNumStableMatchings, PMF.integral_eq_sum]
  exact Finset.sum_pos' (fun i _ ↦ smul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
    ⟨ω, Finset.mem_univ _, smul_pos hw (Nat.cast_pos.mpr hc)⟩

/-- One-sided Chebyshev comparison on the score space; `z` is the truncated count already
divided by the mean. The event on the left concerns the full count on preference profiles. -/
theorem sq_mul_tail_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rank : Ω → Profile n}
    (hrank : MeasurePreserving rank P (uniformProfile n).toMeasure)
    {z : Ω → ℝ} (hz : ∀ x, z x ≤ numStableMatchings (rank x) / expectedNumStableMatchings n)
    (hi : Integrable (fun x ↦ (z x - 1) ^ 2) P) {a : ℝ} (ha : 0 < a) :
    a ^ 2 * (uniformProfile n).toMeasure.real
      {ω | (numStableMatchings ω : ℝ) ≤ (1 - a) * expectedNumStableMatchings n} ≤
      ∫ x, (z x - 1) ^ 2 ∂P := by
  let E : Set (Profile n) := {ω | (numStableMatchings ω : ℝ) ≤ (1-a) * expectedNumStableMatchings n}
  have hE : MeasurableSet E := trivial
  have sub : rank ⁻¹' E ⊆ {x | a^2 ≤ (z x-1)^2} := by
    intro x hx
    have h := (hz x).trans ((div_le_iff₀ (mean_pos n)).mpr hx)
    exact (by nlinarith [sq_nonneg (1-z x-a), mul_nonneg ha.le (show 0 ≤ 1-z x-a by linarith)] :
      a^2 ≤ (z x-1)^2)
  calc
    _ = a^2 * P.real (rank ⁻¹' E) := congrArg _ (hrank.measureReal_preimage hE.nullMeasurableSet).symm
    _ ≤ a^2 * P.real {x | a^2 ≤ (z x-1)^2} :=
      mul_le_mul_of_nonneg_left (measureReal_mono sub) (sq_nonneg _)
    _ ≤ _ := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _) hi _

section Moments

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {z : (n : ℕ) → Ω n → ℝ}

theorem centered_integrable {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (h₁ : Integrable f ν)
    (h₂ : Integrable (fun x ↦ f x ^ 2) ν) : Integrable (fun x ↦ (f x - 1)^2) ν := by
  apply ((h₂.sub (h₁.const_mul 2)).add (integrable_const (1 : ℝ))).congr
  filter_upwards with x
  change f x ^ 2 - 2 * f x + 1 = (f x - 1)^2
  ring

theorem centered_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (h₁ : Integrable f ν)
    (h₂ : Integrable (fun x ↦ f x ^ 2) ν) :
    ∫ x, (f x - 1)^2 ∂ν = (∫ x, f x ^ 2 ∂ν) - 2 * (∫ x, f x ∂ν) + 1 := by
  calc
    _ = ∫ x, (f x ^ 2 - 2 * f x) + 1 ∂ν := integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    _ = _ := by
      have hs : Integrable (fun x ↦ f x^2 - 2*f x) ν := h₂.sub (h₁.const_mul 2)
      rw [integral_add hs (integrable_const (1 : ℝ)),
        integral_sub h₂ (h₁.const_mul 2), integral_const_mul]
      simp

/-- The second moment needs only an upper bound: nonnegativity supplies the other side. -/
theorem centered_tendsto (h₁ : ∀ n, Integrable (z n) (P n))
    (h₂ : ∀ n, Integrable (fun x ↦ z n x ^ 2) (P n))
    (hmean : Tendsto (fun n ↦ ∫ x, z n x ∂P n) atTop (𝓝 1))
    (hsecond : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (∫ x, z n x ^ 2 ∂P n) ≤ 1 + δ) :
    Tendsto (fun n ↦ ∫ x, (z n x - 1)^2 ∂P n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact .of_forall fun n ↦ hb.trans_le (integral_nonneg fun _ ↦ sq_nonneg _)
  · intro b hb
    have low := (tendsto_order.mp hmean).1 (1 - b/4) (by linarith)
    filter_upwards [low, hsecond (b/4) (by linarith)] with n hlow hupp
    rw [centered_integral (h₁ n) (h₂ n)]
    linarith

variable {rank : (n : ℕ) → Ω n → Profile n}

/-- The lower-tail conclusion holds along the entire sequence, for every positive threshold
gap, even though the truncation may depend on more information than the induced ranks. -/
theorem tail_tendsto_of_truncated_moments
    (hrank : ∀ n, MeasurePreserving (rank n) (P n) (uniformProfile n).toMeasure)
    (hbound : ∀ n x, z n x ≤ numStableMatchings (rank n x) / expectedNumStableMatchings n)
    (h₁ : ∀ n, Integrable (z n) (P n)) (h₂ : ∀ n, Integrable (fun x ↦ z n x ^ 2) (P n))
    (hmean : Tendsto (fun n ↦ ∫ x, z n x ∂P n) atTop (𝓝 1))
    (hsecond : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (∫ x, z n x ^ 2 ∂P n) ≤ 1 + δ)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n ↦ (uniformProfile n).toMeasure.real
      {ω | (numStableMatchings ω : ℝ) ≤ (1-a) * expectedNumStableMatchings n}) atTop (𝓝 0) := by
  have hc := (centered_tendsto h₁ h₂ hmean hsecond).div_const (a^2)
  rw [zero_div] at hc
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hc
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  simpa only [mul_comm] using
    sq_mul_tail_le (hrank n) (hbound n) (centered_integrable (h₁ n) (h₂ n)) ha

/-- Refutes the *exact* private conjecture, conditional on the two normalized truncation
moments and their score-space realization. No open conjecture theorem is imported. -/
theorem not_nonconcentration_of_truncated_moments
    (hrank : ∀ n, MeasurePreserving (rank n) (P n) (uniformProfile n).toMeasure)
    (hbound : ∀ n x, z n x ≤ numStableMatchings (rank n x) / expectedNumStableMatchings n)
    (h₁ : ∀ n, Integrable (z n) (P n)) (h₂ : ∀ n, Integrable (fun x ↦ z n x ^ 2) (P n))
    (hmean : Tendsto (fun n ↦ ∫ x, z n x ∂P n) atTop (𝓝 1))
    (hsecond : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (∫ x, z n x ^ 2 ∂P n) ≤ 1 + δ) :
    ¬ Nonconcentration := by
  rintro ⟨a, p, ha, hp, h⟩
  have ht := tail_tendsto_of_truncated_moments hrank hbound h₁ h₂ hmean hsecond ha.1
  obtain ⟨n, hge, hlt⟩ := (h.and ((tendsto_order.mp ht).2 p hp.1)).exists
  exact (not_lt_of_ge hge) hlt

end Moments
end StableMatchingRefutation
