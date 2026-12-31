# Blueprint: infinitely many full-reptend primes (base 10), from gln's GRH

Target (Mathlib vocabulary only, never changes):

```lean
theorem Gauss.infinite_full_reptend_primes :
    {p : ℕ | p.Prime ∧ orderOf (10 : ZMod p) = p - 1}.Infinite
```

The proof is Hooley's 1967 argument, with three simplifications relative to the original plan
(see "Deviations" at the end): smooth weights instead of sharp cutoffs, a **union bound over
prime `q` only** (no inclusion–exclusion, no Artin constant, no composite Kummer fields), and
only **one-sided** information about split primes.

## 0. Notation and parameters

* `δ ∈ ℕ`, `δ ≥ 1`; the final proof uses `δ = 2000`.
* `w δ k n = δ^(k+1) (log n)^k / (k! · n^(δ+1))`, `W δ k n = log n · w δ k n`,
  `mass δ k S = ∑_{n ∈ S} W δ k n` (`Gauss/Weights.lean`).
* With `u = log n`: `n · W(n) = δ^(k+1) u^(k+1) e^(-δu) / k!`, a Gamma shape in `u` with mode
  `(k+1)/δ`.  Heuristically "`x = e^(k/δ)`" and `mass` lives on `n = x^(1+o(1))`.
* `∫_1^∞ W(t) dt = (k+1)/δ`, `sup_t t·W(t) ≤ √(k+1)` (Stirling), `sup_n W(n) ≤ (k+1)(δ/(δ+1))^(k+1)`.
* `K q` = splitting field of `X^q - 10` over `ℚ` (`Gauss/Kummer/Defs.lean`), `q` prime.
* Thresholds, all of the form `e^(c·k)`:
  `ξ₂ = J = e^(a k)`, `ξ₃ = e^(b k)`, tail beyond `ξ₃·J = e^((a+b)k)`.
  Final values: `a = 999/4000000`, `b = 1002/4000000`
  (i.e. `ξ₂ = J = x^0.4995`, `ξ₃ = x^0.501`, tail beyond `x^1.0005`).

## 1. Decomposition (`Main/Decomposition.lean`, elementary)

Let `p` be prime.  If `p ∣ 10` then `p ∈ {2,5}`.  Otherwise `10` is a unit mod `p`,
`10^(p-1) = 1`, and by `orderOf_eq_of_pow_and_pow_div_prime`, if `orderOf 10 ≠ p-1` there is a
prime `q ∣ p-1` with `10^((p-1)/q) = 1` in `ZMod p`.  Put `j = (p-1)/q ≥ 1`.

* `q ≤ ⌊ξ₂⌋`: `p ∈ Split q`.
* else if `j ≤ J`: `p ∣ 10^j - 1`, so `p ∈ Bad4 J`.
* else `j > J`, so `p > qJ`.  If `q ≤ ⌊ξ₃⌋`: `p ∈ Mid q J` (as `p ≡ 1 mod q`).
* else `q > ξ₃` and `p > ξ₃ J`: tail.

Hence `{primes} ⊆ Good ∪ {2,5} ∪ ⋃_{q ≤ ξ₂} Split q ∪ ⋃_{ξ₂<q≤ξ₃} Mid q J ∪ Bad4 J ∪ {n > ξ₃J}`
and, by subadditivity of `mass`,

`mass(Good) ≥ mass(primes) − mass{2,5} − Σ_{q≤ξ₂} mass(Split q) − Σ_{ξ₂<q≤ξ₃} mass(Mid q J)
  − mass(Bad4 J) − mass(tail)`.

## 2. Analytic input (`Analytic/Growth.lean`, `Analytic/SmoothedCount.lean`)

For a number field `F` let `Λ_F = NumberField.vonMangoldt F` and `Z_F = entireZeta F`
(`= (s-1)ζ_F(s)`).  Near `s = 1+δ`, `logDeriv Z_F = 1/(s-1) − LSeries Λ_F`.  Taking `k`-th
derivatives at `1+δ` (exactly as gln does at `s = 2`):

`∑ Λ_F(n) w δ k n − 1 = ± (δ^(k+1)/k!) · (logDeriv Z_F)^(k)(1+δ)`.

Under RH for `F`, `Z_F` has no zeros in `Re s > 1/2`, in particular none in the disc
`B(1+δ, δ+1/2)`.  gln's `norm_iteratedDeriv_logDeriv_le` (Borel–Carathéodory) gives, for
`r < R < δ+1/2` and any nonvanishing `g` with `‖g‖ ≤ C‖g(c)‖` on `B(c,R)`:
`‖(logDeriv g)^(k)(c)‖ ≤ (k+1)! · (2r/(R−r)) · log C / r^(k+1)`.
As in gln, apply it to `g₁ = Z_F · η` and `g₂ = η`, `η(z) = ξ_F(z+2)`, and subtract.

**Growth (C1).**  `log C ≤ A(δ)·([F:ℚ] + log|d_F|)`.  Ingredients, all in gln:
`ξ_F(s) = s(s−1)E(s) + h` with `‖E(s)‖ ≤ E(b)` for `Re s ∈ [1−b, b]` (from
`exists_entire_completed_dedekindZeta`; gln's `norm_dedekindXi_sub_le` is the case `b = 6`);
`Γ_F(s+2)/Γ_F(s) = |d_F| · (s/2π)^(r₁+r₂) ((s+1)/2π)^(r₂)` (see
`norm_dedekindGammaFactor_add_two_le`; on a disc of radius `~δ` this costs a factor
`(const·δ)^[F:ℚ]`, which is where `[F:ℚ]` enters); `‖ζ_F(s)‖ ≤ ζ_F(σ)` for `Re s ≥ σ > 1`
(`norm_dedekindZeta_le`); and, if needed, `ζ_F(σ) ≤ ζ(σ)^[F:ℚ]` from
`vonMangoldt_le` and `dedekindZeta_eq_ofLogDeriv_vonMangoldt`.

**Result (C2).**  For `δ ≥ 1`, `0 < r < δ+1/2` there is `C = C(δ,r)` such that for every
number field `F` satisfying RH and every `k`:

`|∑ Λ_F(n) w δ k n − 1| ≤ C (k+1) ([F:ℚ] + log|d_F|) (δ/r)^k`.

`NumberField.RiemannHypothesis F` for all `F` is `Gauss.dedekindRH` (`Bridge.lean`), from
`GaussianFoundations.Main.hecke` applied to the trivial Hecke character, the identity theorem
(`MeromorphicOn.eq_of_eqOn_one_lt_re` in gln), `entireZeta_ne_zero` on `Re s ≥ 1`,
`dedekindXi_eq_zero_iff` and `dedekindXi_one_sub`.

## 3. Total mass (`Main/Total.lean`)

`Λ_ℚ ≤ Λ` (`vonMangoldt_le`, `[ℚ:ℚ] = 1`), so by §2 with `F = ℚ`, `r = δ + 1/4`:
`∑ Λ(n) w(n) ≥ 1 − o(1)`.  Proper prime powers are negligible: with
`(log n)^k/k! ≤ n^A/A^k` and `A = δ + 1/4`, `w(n) ≤ δ (δ/A)^k n^(−3/4)`, and
`∑_{n = m^j, j ≥ 2} log n · n^(−3/4) < ∞`.  Hence `mass(primes) ≥ 1 − o(1)`.

## 4. Range (ii): `q ≤ ξ₂` (`Kummer/*`, `Main/SmallRange.lean`)

**Splitting (B1).**  Let `q` be prime, `p ∤ 10` prime, `q ∣ p−1`, `10^((p−1)/q) ≡ 1 mod p`.
Let `G = Gal(K_q/ℚ)`, `Q` a prime of `𝓞_{K_q}` over `p`, and suppose `σ ∈ G` acts as `x ↦ x^p`
mod `Q` (gln: `ActsAsPow σ p Q`).  For a root `ρ` of `X^q − 10`:
`ρ^p = ρ·(ρ^q)^((p−1)/q) = ρ·10^((p−1)/q) ≡ ρ mod Q`, so `σρ ≡ ρ mod Q`.  Distinct roots are
distinct mod `Q` because `∏_{ρ'≠ρ}(ρ−ρ') = qρ^(q−1) ∉ Q` (`p ≠ q`, `p ∤ 10`).  So `σ` fixes every
root, `σ = 1`.  By gln's `sum_frobeniusVonMangoldt` (base `ℚ`):
`frobeniusVonMangoldt K_q 1 p = |G|·Λ_ℚ(p) = [K_q:ℚ]·log p`, and each `Q` counted there has
residue field `𝔽_p`, hence norm `p`, hence is counted in `Λ_{K_q}(p)`:

`Λ_{K_q}(p) ≥ [K_q:ℚ] · log p`.

**Degree (B2).**  `[K_q:ℚ] = q(q−1)`: `X^q − 10` is irreducible (Eisenstein at 2 or 5), so
`q ∣ [K_q:ℚ]`; the ratio of two roots is a primitive `q`-th root of unity, so `(q−1) ∣ [K_q:ℚ]`;
and `K_q = ℚ(α, ζ)` has degree `≤ q(q−1)`.

**Discriminant (B3).**  The `q²` elements `ζ^i α^j` (`0 ≤ i,j < q`) are algebraic integers
spanning `K_q`, all of whose conjugates have absolute value `< 10`.  Choose a `ℚ`-basis `β` among
them.  Then `|d_K| ≤ |disc(β)|` (index formula) and `|disc β| = |det Tr(β_iβ_j)| ≤ n!(100n)^n`
(`Matrix.det_le`), `n = q(q−1)`.  So `log|d_{K_q}| ≤ n(2 log n + log 100) ≤ 12 q² log q`.

**Assembly.**  For `p ∈ Split q`: `W(p) ≤ Λ_{K_q}(p) w(p)/n_q`, so with `r` chosen so that
`δ e^a < r < δ + 1/2`:

`mass(Split q) ≤ (1/n_q)·∑Λ_{K_q} w ≤ 1/(q(q−1)) + C(k+1)(1 + 12 log q · q/(q−1))(δ/r)^k`.

Summing over the at most `ξ₂` primes `q ≤ ξ₂ = e^(ak)`:

`Σ_{q≤ξ₂} mass(Split q) ≤ Σ_q 1/(q(q−1)) + C'(k+1)(1 + ak)·(e^a δ/r)^k = Σ_q 1/(q(q−1)) + o(1)`,

and `Σ_{q prime} 1/(q(q−1)) ≤ 1/2 + 1/6 + 1/20 + 1/42 + Σ_{n≥11} 1/(n(n−1)) = 0.8405 < 17/20`.

## 5. Range (iii): `ξ₂ < q ≤ ξ₃` (`Sieve/BrunTitchmarsh.lean`, `PartialSummation.lean`,
`Main/MiddleRange.lean`)

**Brun–Titchmarsh (D).**  `∃ M₀`, for `q` prime and `t ≥ M₀ q`:
`#{p ≤ t : p ≡ 1 mod q} ≤ 4t/((q−1) log(t/q))`.  (True with `2` in place of `4`.)

**Partial summation (E2).**  If `S ⊆ (T₀,∞)` and `#{n ∈ S : n ≤ t} ≤ Bt` for `t ≥ T₀`, then
`mass δ k S ≤ B((k+1)/δ + √(k+1))`.  Proof: `W` is unimodal on `[1,∞)` with peak `t*`; with
`g = max(−W', 0)`, `W(n) ≤ ∫_n^∞ g`, so `mass S ≤ ∫ g(t) N_S(t) dt ≤ B∫_{t*}^∞ (−W')t dt
= B(t*W(t*) + ∫_{t*}^∞ W) ≤ B(√(k+1) + (k+1)/δ)`.

**Reciprocals of primes (E2).**  From `θ(x) ≤ x log 4` (Mathlib `Chebyshev.theta_le_log4_mul_x`)
and Abel summation: `Σ_{Y<q≤Z} 1/q ≤ log 4 · (1 + log Z − log Y)/log Y`.

**Assembly.**  For `q` prime in `(ξ₂, ξ₃]` and `t ≥ qJ` (with `J ≥ M₀`):
`#{p ∈ Mid q J : p ≤ t} ≤ 4t/((q−1) log J)`, so
`mass(Mid q J) ≤ (4/((q−1)·ak))·((k+1)/δ + √(k+1))`, and

`Σ_{ξ₂<q≤ξ₃} mass(Mid q J) ≤ (4/(aδ))·log 4·(b/a − 1) + o(1)`.

## 6. Range (iv) and the tail (`LargeRange.lean`, `WeightsBasic.lean`)

`#Bad4 J ≤ Σ_{j≤J} ω(10^j − 1) ≤ Σ_{j≤J} j·log₂10 ≤ 4J²`, each element has weight
`≤ (k+1)(δ/(δ+1))^(k+1)`, so `mass(Bad4 e^(ak)) ≤ 4(k+1)(e^(2a) δ/(δ+1))^k → 0` when
`e^(2a) δ < δ + 1`.

Tail: for `0 < τ < δ`, `W(n) ≤ (k+1)(δ/(δ−τ))^(k+1) n^(−1−τ)`, so
`mass{n > N} ≤ (k+1)(δ/(δ−τ))^(k+1) N^(−τ)/τ`; with `N = e^(ck)`, `c > 1/δ`, and `τ` small this
tends to `0`.

## 7. Conclusion (`Main.lean`)

With `δ = 2000`, `a = 999/4000000`, `b = 1002/4000000`:

* §4 needs `e^a δ < δ + 1/2`: from `e^a ≤ 1/(1−a)` it suffices that `aδ + a/2 < 1/2`
  (`0.4995001… < 0.5`).
* §6 needs `e^(2a) δ < δ + 1`: suffices `2aδ + 2a < 1` (`0.9990005 < 1`).
* Tail needs `a + b > 1/δ`: `2001/4000000 > 2000/4000000`.
* §5 gives `(4/(aδ))·log 4·(b/a − 1) = (4/0.4995)·log 4·(3/999) < 0.034` (using `log 4 < 1.39`).

So for every `ε > 0`, eventually in `k`:
`mass(Good) ≥ (1 − ε) − ε − (17/20 + ε) − (0.034 + ε) − ε − ε ≥ 1/10`.
If `Good` were finite, `mass δ k Good → 0` (`tendsto_mass_finite`), a contradiction.

## Deviations from the original plan (and why)

1. **Union bound instead of inclusion–exclusion.**  `1 − Σ_q 1/(q(q−1)) ≈ 0.227 > 0` already,
   so the Möbius sum over squarefree `m`, Artin's constant, and the fields `K_m` for composite
   `m` are unnecessary.  Only `K_q` for prime `q` appears; its degree is elementary.
2. **One-sided splitting information.**  Only `Λ_{K_q}(p) ≥ [K_q:ℚ] log p` for the relevant `p`
   is needed (an upper bound for the bad set), not an exact count of split primes; prime powers
   and ramified primes never need to be subtracted on the `K_q` side.
3. **`δ = 2000`, not 16.**  With smooth weights the analytic range stops at `x^θ`,
   `θ = δ log(1 + 1/2δ) < 1/2`, and the Brun–Titchmarsh range `(x^θ, x^(1/2+))` costs
   `≈ 2c·log 4·(3/(4δ))`; the union-bound margin is `≈ 0.16`, so `δ` must be large.  `δ` is free:
   all constants depending on `δ` are existential.
4. **Fixed `J`** (depending on `k` only) in ranges (iii)/(iv) instead of a `p`-dependent cutoff,
   plus a Chernoff bound for the upper tail.  No lower-tail estimate is needed.
5. **Reciprocal prime sum via Chebyshev** (`θ(x) ≤ x log 4`), costing a factor `log 4` instead of
   needing Mertens' theorem.
