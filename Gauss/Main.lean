import Gauss.Statement
import Gauss.LargeRange
import Gauss.Main.Decomposition
import Gauss.Main.Total
import Gauss.Main.SmallRange
import Gauss.Main.MiddleRange

/-!
# Infinitely many full reptend primes (Agent F4)

Parameters: `δ = 2000`, `a = 999/4000000`, `b = 1002/4000000` (see `Gauss/BLUEPRINT.md`).
-/

namespace Gauss

theorem infinite_full_reptend_primes :
    {p : ℕ | p.Prime ∧ orderOf (10 : ZMod p) = p - 1}.Infinite := by
  sorry

end Gauss
