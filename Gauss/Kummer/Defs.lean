import Mathlib

/-!
# The Kummer fields `K q` (definitions only — frozen)
-/

open Polynomial

namespace Gauss

/-- The Kummer field `K q = ℚ(ζ_q, 10^{1/q})`: the splitting field of `X^q - 10` over `ℚ`. -/
abbrev K (q : ℕ) : Type := (X ^ q - C (10 : ℚ) : ℚ[X]).SplittingField

instance (q : ℕ) : NumberField (K q) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (K q)).injective
  to_finiteDimensional := inferInstance

end Gauss
