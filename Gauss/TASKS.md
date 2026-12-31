# Tasks

Every agent first reads `Gauss/AGENTS.md` (rules, environment) and the cited sections of
`Gauss/BLUEPRINT.md`.  Each agent owns exactly the file(s) listed and proves exactly the
theorems stubbed there, without changing their statements.

Frozen definition files (nobody edits): `Gauss/Statement.lean`, `Gauss/Weights.lean`,
`Gauss/Ranges.lean`, `Gauss/Kummer/Defs.lean`.

| Agent | File | Theorems | Blueprint |
|---|---|---|---|
| A  | `Gauss/Bridge.lean` | `dedekindRH` | §2 |
| B1 | `Gauss/Kummer/Splitting.lean` | `le_vonMangoldt_K` | §4 |
| B2 | `Gauss/Kummer/Degree.lean` | `finrank_K` | §4 |
| B3 | `Gauss/Kummer/Discr.lean` | `log_abs_discr_K_le` | §4 |
| C1 | `Gauss/Analytic/Growth.lean` | `norm_iteratedDeriv_logDeriv_entireZeta_le` | §2 |
| C2 | `Gauss/Analytic/SmoothedCount.lean` | `summable_vonMangoldt_mul_w_field`, `abs_tsum_vonMangoldt_mul_w_sub_one_le` | §2 |
| D  | `Gauss/Sieve/BrunTitchmarsh.lean` | `brunTitchmarsh` | §5 |
| E1 | `Gauss/WeightsBasic.lean` | all 13 lemmas | §0, §3, §6 |
| E2 | `Gauss/PartialSummation.lean` | `mass_le_of_count_le`, `sum_inv_primes_le` | §5 |
| E3 | `Gauss/LargeRange.lean` | `finite_Bad4`, `ncard_Bad4_le`, `tendsto_mass_Bad4` | §6 |
| F0 | `Gauss/Main/Decomposition.lean` | `primes_subset` | §1 |
| F1 | `Gauss/Main/Total.lean` | `eventually_mass_primes_ge` | §3 |
| F2 | `Gauss/Main/SmallRange.lean` | `eventually_sum_mass_Split_le` | §4 |
| F3 | `Gauss/Main/MiddleRange.lean` | `eventually_sum_mass_Mid_le` | §5 |
| F4 | `Gauss/Main.lean` | `infinite_full_reptend_primes` | §7 |
| G  | `Gauss/AUDIT.md` | independent audit, fresh context, last | — |

Expected tools per agent:

* **A** — `GaussianFoundations.Main.hecke` with the trivial Hecke character (`χ = 1` off `⊥`,
  `𝔪 = ⊤`, `t = n = 0`); `Hecke.IsPower (s-1)` fails for `Re s ≠ 1` by comparing norms;
  `MeromorphicOn.eq_of_eqOn_one_lt_re`; `entireZeta_eq_sub_one_mul_dedekindZeta`,
  `entireZeta_ne_zero`, `dedekindXi_eq_zero_iff`, `dedekindXi_one_sub`.  Check
  `GaussianFoundations.Main.hecke_line` / `Statement.CriticalLine` first.
* **B1** — gln `ActsAsPow`, `frobeniusVonMangoldt`, `sum_frobeniusVonMangoldt` with base `ℚ` and
  `G = (K q ≃ₐ[ℚ] K q)` (`IsGaloisGroup`); `Polynomial.IsSplittingField`, roots of `X^q - 10` are
  integral; derivative `q X^(q-1)` for separation of roots mod `Q`.
* **B2** — Eisenstein (`Polynomial.IsEisensteinAt`/`irreducible_of_eisenstein_criterion`) for
  `X^q - 10`; `Polynomial.cyclotomic.irreducible_rat`, `IsPrimitiveRoot`; coprime degrees.
* **B3** — `Algebra.discr`, `Algebra.discr_of_matrix_mulVec`/`vecMul`, `Algebra.trace_eq_sum_embeddings`,
  `Matrix.det_le`, `NumberField.discr` vs. `Algebra.discr ℚ` of an integral basis.
* **C1** — `exists_entire_completed_dedekindZeta` (the `E`, `h` decomposition),
  `dedekindGammaFactor_eq`, `norm_dedekindZeta_le`, `norm_iteratedDeriv_logDeriv_le`; follow the
  proof of `RiemannHypothesis.norm_iteratedDeriv_logDeriv_entireZeta_le` line by line.
* **C2** — follow `LSeries.hasSum_smoothedCount_and_iteratedDeriv_eq` and
  `RiemannHypothesis.abs_smoothedCount_sub_one_le` with `2` replaced by `δ + 1`.
* **D** — `Mathlib/NumberTheory/SelbergSieve.lean` (has the `Λ²` upper-bound sieve set-up);
  sift `{1 + q m : m ≤ t/q}` by primes `ℓ ≤ z`, `ℓ ≠ q`.
* **E1** — `Real.pow_div_factorial_le_exp`-style bounds `(log n)^k/k! ≤ n^A/A^k`; `Real.summable_nat_rpow_inv`.
* **E2** — `Mathlib/NumberTheory/AbelSummation.lean`, `Stirling` (`Mathlib/Analysis/SpecialFunctions/Stirling.lean`),
  `Chebyshev.theta_le_log4_mul_x`.
* **E3** — `Nat.primeFactors`, `Nat.card_primeFactors_le`-style bounds (`2^ω(n) ≤ n`).
* **F0–F4** — the stub statements of everything above, `Filter.Eventually`, `tsum` monotonicity.
