module
public import StableMatchingRefutation.ComparableAngleCaps
/-! # Sharp fixed-label angular factor for comparable stable matchings -/
@[expose] public section
namespace StableMatchingRefutation

/-- Lower bound on the total angular quadratic penalty on the joint typical sector. -/
noncomputable def comparableSharpPenalty (n m : ℕ) (α ε : ℝ) : ℝ :=
  (((m : ℝ)-2)/n)*(2-ε) + ((((m : ℝ)-2)/n)*(1-α))*(1-ε) +
    ((((n : ℝ)-2)/m)*(1-α)^2)*(2-ε)

/-- Matched-column omission cost times the aggregate quadratic saving. -/
noncomputable def comparableSharpFactor (n m : ℕ) (α ε : ℝ) : ℝ :=
  let τ := comparableAngleCap n
  Real.exp (4/(1-2*τ) - (1-48*(3*τ/(1-2*τ)))*comparableSharpPenalty n m α ε)

end StableMatchingRefutation
