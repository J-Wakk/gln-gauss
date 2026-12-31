import Gauss.Weights

/-!
# The sets of primes used in the decomposition (definitions only — frozen)
-/

namespace Gauss

/-- Primes with `10` as a primitive root. -/
def Good : Set ℕ := {p | p.Prime ∧ orderOf (10 : ZMod p) = p - 1}

/-- Primes `p ∤ 10` for which the prime `q` witnesses that `10` is not a primitive root:
`q ∣ p - 1` and `10^((p-1)/q) = 1` in `ZMod p`.  These split completely in `K q`. -/
def Split (q : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ¬p ∣ 10 ∧ q ∣ p - 1 ∧ (10 : ZMod p) ^ ((p - 1) / q) = 1}

/-- Primes `p ≡ 1 mod q` with `p > q * J`. -/
def Mid (q : ℕ) (J : ℝ) : Set ℕ := {p | p.Prime ∧ p ≡ 1 [MOD q] ∧ (q : ℝ) * J < p}

/-- Primes dividing `10^j - 1` for some `1 ≤ j ≤ J`. -/
def Bad4 (J : ℝ) : Set ℕ := {p | p.Prime ∧ ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ J ∧ p ∣ 10 ^ j - 1}

/-- The primes `q ≤ ξ`. -/
noncomputable def smallPrimes (ξ : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊ξ⌋₊).filter Nat.Prime

/-- The primes `q` with `⌊ξ₂⌋ < q ≤ ⌊ξ₃⌋`. -/
noncomputable def midPrimes (ξ₂ ξ₃ : ℝ) : Finset ℕ := (Finset.Ioc ⌊ξ₂⌋₊ ⌊ξ₃⌋₊).filter Nat.Prime

end Gauss
