import Mathlib

/-!
# Smooth weights (definitions only — frozen, no proofs here)

`w δ k n = δ^(k+1) (log n)^k / (k! n^(δ+1))`.  With `u = log n` the function
`n ↦ n * log n * w δ k n` is a Gamma density in `u` with shape `k+2`, rate `δ`; the mass of
`W δ k` sits at `log n ≈ k/δ`.
-/

namespace Gauss

/-- The smooth weight `δ^(k+1) (log n)^k / (k! n^(δ+1))`. -/
noncomputable def w (δ k n : ℕ) : ℝ :=
  (δ : ℝ) ^ (k + 1) * Real.log n ^ k / (k.factorial * (n : ℝ) ^ (δ + 1))

/-- The weight attached to a prime: `log n * w δ k n`. -/
noncomputable def W (δ k n : ℕ) : ℝ := Real.log n * w δ k n

/-- The `W`-mass of a set of natural numbers. -/
noncomputable def mass (δ k : ℕ) (S : Set ℕ) : ℝ := ∑' n, S.indicator (W δ k) n

end Gauss
