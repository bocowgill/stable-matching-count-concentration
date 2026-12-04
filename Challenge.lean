/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

/-!
# Concentration of the stable matching count in a random market

Two sides of size n draw independent uniform strict preferences. We compare the count of stable
complete matchings with its expectation under that same law. The first theorem is concentration
in mean absolute deviation. The second excludes any Gaussian limit of strictly positive fixed
variance for the logarithm of the ratio. It does not exclude a central limit theorem on a finer scale.
-/

open scoped ENNReal

namespace PMF

/-- The uniform probability mass function on a nonempty finite type. -/
noncomputable def fintypeUniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · exact_mod_cast Fintype.card_ne_zero
    · exact ENNReal.natCast_ne_top _)

@[simp]
theorem fintypeUniform_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    fintypeUniform α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [fintypeUniform]

end PMF

namespace StableMarriage

/-- A preference profile for `n` men and `n` women. Each permutation maps a candidate to their
rank, with lower ranks preferred. -/
structure Profile (n : ℕ) where
  /-- The rank that each man assigns to each woman. -/
  manRank : Fin n → Equiv.Perm (Fin n)
  /-- The rank that each woman assigns to each man. -/
  womanRank : Fin n → Equiv.Perm (Fin n)
  deriving Inhabited

/-- Preference profiles form a finite type. -/
instance {n : ℕ} : Fintype (Profile n) :=
  Fintype.ofEquiv
    ((Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n)))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.manRank, p.womanRank)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A complete matching of `n` men to `n` women. -/
abbrev Matching (n : ℕ) := Equiv.Perm (Fin n)

/-- A man and woman form a blocking pair when they are not matched to each other and each ranks
the other above their current partner. -/
def IsBlockingPair {n : ℕ} (p : Profile n) (μ : Matching n) (m w : Fin n) : Prop :=
  μ m ≠ w ∧
    p.manRank m w < p.manRank m (μ m) ∧
      p.womanRank w m < p.womanRank w (μ.symm w)

/-- A matching is stable when it has no blocking pair. -/
def IsStable {n : ℕ} (p : Profile n) (μ : Matching n) : Prop :=
  ∀ m w, ¬ IsBlockingPair p μ m w

/-- The number of stable complete matchings for a preference profile. -/
noncomputable def numStableMatchings {n : ℕ} (p : Profile n) : ℕ := by
  classical
  exact Fintype.card {μ : Matching n // IsStable p μ}

/-- The discrete measurable structure on preference profiles. -/
instance {n : ℕ} : MeasurableSpace (Profile n) := ⊤

/-- The uniform probability mass function on preference profiles. -/
noncomputable def uniformProfile (n : ℕ) : PMF (Profile n) :=
  PMF.fintypeUniform (Profile n)

/-- The expected number of stable matchings under the uniform profile distribution. -/
noncomputable def expectedNumStableMatchings (n : ℕ) : ℝ :=
  ∫ p, (numStableMatchings p : ℝ) ∂((uniformProfile n).toMeasure)

end StableMarriage

open Filter MeasureTheory StableMarriage
open scoped NNReal Topology

namespace StableMatchingCount

/-- The normalized stable-matching count converges to one in mean absolute deviation. -/
theorem concentration :
    Tendsto (fun n ↦ ∫ p, |(numStableMatchings p : ℝ) / expectedNumStableMatchings n - 1|
      ∂(uniformProfile n).toMeasure) atTop (𝓝 0) := by
  sorry

/-- Without further rescaling, the log ratio has no Gaussian limit of positive variance. -/
theorem no_fixed_lognormal_limit :
    ¬ ∃ (m : ℝ) (v : ℝ≥0), 0 < v ∧
      TendstoInDistribution
        (fun (n : ℕ) (p : Profile n) ↦ Real.log ((numStableMatchings p : ℝ) /
          expectedNumStableMatchings n))
        atTop id (fun n ↦ (uniformProfile n).toMeasure) (ProbabilityTheory.gaussianReal m v) := by
  sorry

end StableMatchingCount
