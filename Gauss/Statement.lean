import Mathlib

/-!
# Target statement

Infinitely many primes `p` have `10` as a primitive root mod `p`
(equivalently `1/p` has decimal period `p - 1`).  The statement uses Mathlib vocabulary only.
The theorem itself is `Gauss.infinite_full_reptend_primes` in `Gauss/Main.lean`.
-/

namespace Gauss

/-- The target proposition, verbatim. -/
def Target : Prop := {p : ℕ | p.Prime ∧ orderOf (10 : ZMod p) = p - 1}.Infinite

end Gauss
