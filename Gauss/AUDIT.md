# Independent audit of `Gauss.infinite_full_reptend_primes`

Audited commit: `627b5a240b029bb81f69fae497fc78c46b6f69a1` (branch `gauss`), 2026-12-31, Windows 11,
Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`). The auditor did not write any of the audited code.
"Clone" below means `Z:\DevelopmentMisc\MATHS\gln-audit-clean`.

| # | Item | Verdict |
|---|------|---------|
| 1 | Statement | **PASS** |
| 2 | Clean build + axioms | **PASS** (568 upstream lint/deprecation-type warnings, none about `sorry`, none in `Gauss/`) |
| 3 | Forbidden constructs | **PASS** (upstream macros/`set_option`s listed below) |
| 4 | No existing gln file modified | **PASS** |
| 5 | External kernel replay | **PASS** (`leanchecker --fresh` on everything imported; lean4lean on the theorem's closure) |
| 6 | Sanity numbers | **PASS** |

**What this supports:** the stated theorem has a proof term that two kernel implementations accept from an
empty environment, using only `propext`, `Classical.choice`, `Quot.sound`.
**What it does not support:** no human or auditor has followed the upstream mathematics. The theorem rests
entirely on upstream gln's claimed proof of GRH, about 19,000 constants of `GaussianModel`.

Audit scripts and logs: `gln-audit-clean/.lake/audit/`, `gln-audit-clean/audit-build.log`, and
`Gauss/scratch/audit/` in the main tree. All are git-ignored or untracked.

---

## 1. Statement: PASS

`Stmt.lean` imports `Mathlib` and `Gauss`:

```
example : {p : ℕ | p.Prime ∧ orderOf (10 : ZMod p) = p - 1}.Infinite := Gauss.infinite_full_reptend_primes
```

It compiled (exit 0). A stronger check: the same statement was compiled in `Ref.lean`, which imports **only
Mathlib**, and its elaborated type was compared with the theorem's (`Cmp.lean`):

```
structurally equal (Expr ==): true; equal incl. binder names/info (Expr.equal): true; hashes 4275430030 4275430030
```

So no notation, macro, instance or `open` in gln or Gauss changed how the statement parsed.

Environment walk (`Walk.lean`) over the constants in the theorem's *type*:

```
kind is theorem: true; levelParams []; module Gauss.Main
TYPE closure (through theorem proofs: false): 829 constants; by root [(Mathlib, 371), (Init, 458)]; outside core/Std/Batteries/Mathlib: []
TYPE closure (through theorem proofs: true): 1925 constants; by root [(Mathlib, 659), (Init, 1266)]; outside core/Std/Batteries/Mathlib: []
```

`orderOf` is from `Mathlib.GroupTheory.OrderOfElement`, `ZMod` from `Mathlib.Data.ZMod.Defs`, `Nat.Prime` from
`Mathlib.Data.Nat.Prime.Defs`, and `Set.Infinite` from `Mathlib.Basic.Finite.Defs`.

An earlier version of this check compared `repr` strings and printed `false`. The only difference was a hygienic
binder name (`p._@.StmtOnlyMathlib…` versus `p`) created by the auditor's own quotation. The `Expr.equal` test
above settles it.

`Gauss/Statement.lean` and `Gauss/Main.lean` contain no notation, macro, attribute or instance. The only
instance in `Gauss/` is `NumberField (K q)` (`Gauss/Kummer/Defs.lean:14`). `Gauss.Target` is a separate `def` that
the theorem does not use; the theorem spells out the proposition itself.

**Meaning.** `StmtOnlyMathlib.lean` (Mathlib only, exit 0) proves:

- 7, 17, 19, 23, 29 satisfy the predicate; 0, 1, 2, 3, 5, 11, 13, 31, 37 do not.
- 2 and 5: `10 = 0` in `ZMod p`, so `orderOf` takes its junk value 0, and `0 ≠ p - 1`. The junk value *excludes* them.
- 3: `10 = 1`, so the order is 1, not 2.
- Theorem `meaning`: every `p` in the set is prime, `7 ≤ p`, `0 < orderOf 10`, and 10 is a unit whose powers are all
  of `(ZMod p)ˣ`. Its axioms are the standard three.

`Nat.Prime` excludes `p = 0` (so no `ZMod 0`) and makes the truncation in `p - 1` harmless. The set is not infinite
for a silly reason.

## 2. Clean build + axioms: PASS

```
git clone --branch gauss /z/DevelopmentMisc/MATHS/gln /z/DevelopmentMisc/MATHS/gln-audit-clean
ls .lake                 -> No such file or directory
export LEAN_NUM_THREADS=16; lake exe cache get   -> cache exit 0
lake build Gauss         -> Build completed successfully (9793 jobs).  build exit 0
```

Started 03:49:45, finished 04:24:15. All 869 gln/Gauss modules show as `Built` in the log.

Log scan: `sorry` 0 hits, `error` 0 hits, `warning:` 568 hits. Every warning is in upstream `ForMathlib/`
(448 of them in `ForMathlib/Compatibility/Declarations.lean`). They are unused/unreachable tactics, unused simp
arguments, deprecations, and `[-simp]` on a lemma lacking the attribute. None is in `Gauss/`.

```
'Gauss.infinite_full_reptend_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'GaussianFoundations.Main.hecke' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gauss.dedekindRH' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Configuration:

- Options are only `autoImplicit`, `relaxedAutoImplicit`, `linter.*`, `pp.unicode.fun`, heartbeat/size limits,
  `maxSynthPendingDepth` and `backward.isDefEq.respectTransparency.types`; arguments are only `-j4` and
  `--tstack=400000`. No `moreLeanArgs`, plugin, `precompileModules` or `-D`.
- The Mathlib pin `d13f23b723b8a846827a245b89c10fc7d3f11612` is tag `v4.34.1` of leanprover-community/mathlib4
  ("chore: bump toolchain to v4.34.1"). It is a release-tag commit, not an ancestor of `master`.
- All eight other dependencies match Mathlib's own manifest at that commit. All nine checkouts are clean.

Limitation: Mathlib's `.olean` files came from the Mathlib cache and were not compiled from source here. Item 5
re-checks their contents.

## 3. Forbidden constructs: PASS

**`Gauss/` and `Gauss.lean` at HEAD** (`git grep`). No hits for `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `unsafe`, `extern`, `debug.`, `opaque`, custom `elab`/`macro`/`syntax`/`initialize`, `run_cmd`,
`run_meta`, `#eval`, `modifyEnv`, `addDecl`, `ofReduceBool`, `reduceBool`, `trustCompiler` or `csimp`.

| Hit | Judgement |
|---|---|
| `Gauss/Analytic/Growth.lean:198` `set_option maxHeartbeats 2000000 in` | Harmless: elaboration time limit |
| `Gauss/Analytic/Growth.lean:199`, `SmoothedCount.lean:15,57` `open … in` | Harmless: scoped opens before lemmas |
| `Gauss/Main/SmallRange.lean:99` `decide` | Harmless: ordinary kernel `decide` |

**Upstream import closure**: 869 modules (649 `GaussianModel`, 199 `ForMathlib`, 21 `Gauss`), computed from `import`
lines. No hits for any of the forbidden tokens, nor for `setEnv`, `unsafeCast`, `+kernel`, `bv_decide` or
`import all`. What is there:

| Hit | Judgement |
|---|---|
| `ForMathlib/MatrixLemmas.lean:8`, `ForMathlib/SumInjOnLemmas.lean:8`: `local elab "if_missing"` | The only custom elaborators. They run a normal command if a name is not yet declared. Harmless |
| `ForMathlib/Compatibility02/ScopedAutomation.lean:72,78`: `macro_rules` for `gcongr_discharger`, `macro "later_mathlib"` with `hygiene false` | Opens a scope, removes a simp attribute, sets a heartbeat limit. Harmless |
| `ForMathlib/Compatibility02/Zeta.lean:17` (`lia [..]`); 13 macros, 1 syntax and 1 `macro_rules` in `ForMathlib/Elimination/DegreeHeightBounds.lean:102-280` | Tactic shorthand. Harmless |
| Tactic macros in `GaussianModel/Foundations/`: `…/CategoryOfStructure/Monoidal:139`, `LinearAlgebra/Homomorphisms:46`, `Places/Lattice/Pairs:9,104`, `PlanarCrossing/Circuit/Part01:151-184`, `Sheaves/Supports:184`, `Sites/Independence:78`, `Ultralimits/Product:123` | Tactic shorthand. Harmless |
| 11 local or scoped notations/infixes (`G`, `𝐙`, `Tr`, `E`, `Place`, `rnk`, `dgr`, `⊠`, `𝓤ₙ`) | None reaches `Gauss/Main.lean`'s statement (item 1) |
| `set_option`: `backward.isDefEq.respectTransparency false` (10), `linter.*`, `maxHeartbeats`, `synthInstance.maxHeartbeats`, `hygiene` | Elaborator settings only; none touches the kernel |

**Inside Lean** (read-only walk of the full proof closure):

```
PROOF closure: 125256 constants, 97998 theorems, 3685 modules; by root [(Mathlib, 96988), (Init, 8484), (Std, 2), (ForMathlib, 379), (GaussianModel, 18959), (Batteries, 238), (Gauss, 203), (Aesop, 3)]
axioms: [(Classical.choice, Init.Prelude), (Quot.sound, Init.Prelude), (propext, Init.Core)]
unsafe: []   partial: []   native/sorry: []   missing: []   implemented_by: []
ALL gln/Gauss constants in imported env: 36602; axioms []; opaque 2; unsafe 0
```

"native/sorry" covers `reduceBool`, `reduceNat`, `ofReduceBool`, `ofReduceNat`, `trustCompiler` and `sorryAx`. The two
opaques are the wrappers `irreducible_def` generates (`Places/Main.lean:75`, `Places/Ideal/IdealsToPlaces.lean:11`).

## 4. No existing gln file modified: PASS

`gauss` alone is an ambiguous argument here because of the `Gauss/` folder, so `refs/heads/gauss` was used.

```
$ git diff --diff-filter=MDR --name-status 9924a353b refs/heads/gauss --
M	lakefile.toml
$ git diff 9924a353b refs/heads/gauss -- . ':!Gauss' ':!Gauss.lean'
@@ -1271,3 +1271,8 @@ name = "Top8"
+
+[[lean_lib]]
+name = "Gauss"
+roots = ["Gauss"]
+leanOptions = [{name = "autoImplicit", value = false}]
```

`git ls-remote https://github.com/constantterm/gln` gives `9924a353b78b2920c20fdf585ae0e302d6206451` for both `HEAD` and
`refs/heads/main`. There are no replace refs. No dependency or toolchain module has root `Gauss`, and no `Gauss/` Lean file
existed upstream. Upstream files named `…/Gauss.lean` have different full module names.

## 5. External kernel replay: PASS

**(a) Official kernel, everything imported, from an empty environment** (in the clone):

```
$ time lake env leanchecker --fresh -v Gauss
replaying Gauss with --fresh
real	23m2.234s
exit 0
```

This re-checks every safe, non-partial constant of all 12,134 imported modules, Mathlib and gln included. It is the *same*
C++ kernel, so it detects environment tampering but not kernel bugs.

**(b) lean4lean, a separate kernel written in Lean, on exactly the theorem's closure.** Source: digama0/lean4lean at
`0985461090fdbfc0d69aaf3454bbf9fc25679431`, the last commit before its 4.35 bump. That commit has native reduction removed.
Its toolchain file was changed from 4.34.0 to 4.34.1, and a small auditor-written driver (`AuditL4L.lean`) calls its
`replay` on one declaration.

```
$ lake env …/auditl4l.exe Gauss.Main Gauss.infinite_full_reptend_primes
lean4lean: declarations sent = 121440; constants in resulting env = 125256; theorems = 97998
axioms in resulting env: #[Classical.choice, Quot.sound, propext]
target present as theorem: Gauss.infinite_full_reptend_primes
real	4m17.687s
exit 0
```

The constant and theorem counts equal those of the separate walk in item 3. The driver would also have reported any stored
type or inductive that differs from the rebuilt one; it reported none.

**Negative control.** A module with a bogus `False` inserted through `debug.skipKernelTC`, for which `#print axioms` reports
no axioms, was rejected by both tools (exit 1, "declaration type mismatch").

**Limits of these checks**

- Lean 4.34.1 is three months old. The Lean issue tracker lists later "proof of `False`" reports against the kernel or
  `leanchecker`, for example #15908, #16688, #16730, #16734, #17202 and #17660. The ones read need metaprogramming, edited
  export or `.olean` files, or a replaced prelude. The closure's source contains no such code (item 3).
- Direct checks for the known patterns (`Walk2.lean`): no non-canonical `Nat` literals, no constant stored under another
  name, only the four standard `Quot` constants, every inductive listed in its own block, `Nat` primitives from core `Init`.
- lean4lean shares Lean's runtime, big-number code, `Expr` library and `.olean` reader. nanoda (Rust) was **not** run, because
  no Rust toolchain is installed. A replay from a text export with nanoda would remove that shared base.

## 6. Sanity numbers: PASS

`Gauss/scratch/audit/artin.c`: smallest-prime-factor sieve; 10 is a primitive root iff `10^((p-1)/q) ≠ 1` for each prime `q ∣ p-1`.

| x | π(x) | primes with 10 as primitive root | ratio |
|---|---|---|---|
| 10^2 | 25 | 9 | 0.3600000000 |
| 10^4 | 1,229 | 467 | 0.3799837266 |
| 10^6 | 78,498 | 29,500 | 0.3758057530 |
| 10^7 | 664,579 | 248,881 | 0.3744942287 |
| **10^8** | **5,761,455** | **2,155,288** | **0.3740874484** |

π(10^8) matches the published value. The ratio exceeds Artin's constant 0.3739558136… by about 0.00013. A second program
(`brute.py`, direct order computation without factoring) agrees at 10^4 (467) and 10^5 (3,617). Below 100 the list is 7, 17, 19,
23, 29, 47, 59, 61, 97, consistent with item 1.

---

## Other findings / caveats

1. **Everything hinges on upstream GRH.** The proof uses `GaussianFoundations.Main.hecke` through `Gauss.dedekindRH`. The same
   upstream file also states a proof of Mathlib's `_root_.RiemannHypothesis`. The auditor did not review that mathematics.
2. **The GRH statement is real, not a weakened one.** `GaussianFoundations.Statement.RiemannHypothesis` imports only Mathlib. For
   every number field `K : Type` and every unitary Hecke character, it gives a meromorphic `L` that equals the Dirichlet series
   for `Re s > 1` and has no zero with `Re s > 1/2`, except where a pole is allowed. The trivial character is included.
3. **`NumberField.RiemannHypothesis` is gln's definition, not Mathlib's.** It says zeros of `dedekindXi F` have real part 1/2.
   `dedekindXi` is chosen from an existence theorem, but it is entire and equals `s(s-1)·Γ-factor·ζ_F(s)` for `Re s > 1`, with
   Mathlib's `dedekindZeta`. That determines it uniquely, so the choice hides nothing.
4. **`Gauss/Bridge.lean` is sound on reading.** It applies `hecke` to the trivial character, identifies `L` with
   `entireZeta/(s-1)` by the identity theorem, and uses the functional equation for `Re s < 1/2`. No hypothesis is vacuous.
5. **The new argument has the expected shape.** It is a Hooley-style proof conditional on GRH: prime counts in `ℚ(ζ_q, 10^{1/q})`,
   a sieve for the middle range, and a direct bound for the large range. The auditor read the final assembly, the decomposition,
   the small range, the degree computation and the bridge, but not every proof in `Gauss/`.
6. **No sign of an inconsistent shortcut.** No constant in the closure has type literally `False`. This is weak evidence only, since an
   inconsistency could be hidden in another form.
7. **What a mathematician should look at first:** `GaussianModel/Foundations/Assembly/RiemannHypothesis.lean` (`Join.weilBound`)
   and the instances it combines, then `GaussianModel/Foundations/Hecke/Main.lean`, which turns `WeilBound` into `hecke`.
8. **Trusted and not checked here:** the Lean 4.34.1 binaries installed by elan, the operating system and the hardware.

---

## Addendum: nanoda replay (added after the audit, by the orchestrator, not by the independent auditor)

Run on 2026-12-31 in the clean clone, on the build audited above (commit `627b5a240`). It closes the gap noted
under item 5: nanoda is written in Rust and reads a text export, so it shares neither Lean's runtime nor its
`.olean` reader with the two earlier checkers.

Tools:

- Exporter: leanprover/lean4export at tag `v4.34.0` (`076e8e5`), toolchain file changed to 4.34.1; export format 3.1.0.
- Checker: ammkrn/nanoda_lib at `7aa17cf6d5aca6a298db935f5a317076db2d1e25` (v0.4.33), built with
  `cargo build --release --locked`, Rust 1.101.0 (`x86_64-pc-windows-gnu`).

```
$ lake env …/lean4export.exe Gauss.Main -- Gauss.infinite_full_reptend_primes > gauss-export.ndjson
real 3m41s; 1,452,303,432 bytes; 26,626,525 lines; 97,998 theorems; 3 axioms
sha256 c6c00d4dfc78f19fa1abc340dc20e63f3edcb45b725d9a5f2ae30146f47b5030
```

Configuration (`nanoda-gauss.json`): `permitted_axioms` = `propext`, `Classical.choice`, `Quot.sound`;
`unpermitted_axiom_hard_error: true`; Nat and String extensions on; 16 workers; 1 GB stack per worker.

```
$ nanoda_bin.exe nanoda-gauss.json
theorem Gauss.infinite_full_reptend_primes :
  Set.Infinite
    (Set.ofPred
      (fun (p : Nat) =>
      And (Nat.Prime p) (Eq (orderOf (OfNat.ofNat 10)) (HSub.hSub p (OfNat.ofNat 1))))) :=
  _

axiom propext {a b : Sort 0} : Iff a b → Eq a b
axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α
axiom Quot.sound.{u} {α : Sort u} {r : α → α → Sort 0} {a b : α} :
  r a b → Eq (Quot.mk r a) (Quot.mk r b)

Checked 125256 declarations with no errors
real 0m28.7s
exit 0
```

The declaration count equals the 125,256 constants found by the environment walk (item 3) and by lean4lean (item 5).

Controls, same binary:

- Positive: `Nat.add_comm` exported from `Init`: "Checked 52 declarations with no typechecker errors", exit 0.
- Negative: the auditor's `BadCtl` module (a bogus `False` inserted with `debug.skipKernelTC`) exported and checked,
  single-threaded and with the 16-worker configuration: rejected both times
  (`assertion failed: self.def_eq(u, v)`, exit 101).

Limits: the export is produced by a Lean program, so nanoda checks what the exporter wrote; the printed statement and
the matching counts are the evidence that it wrote the right thing. nanoda's pretty-printer hides implicit arguments,
so the printed statement does not show `ZMod p`; item 1 is the check of the statement itself. Logs and the export are in
`gln-audit-clean/.lake/audit/` (`nanoda-gauss.log`, `nanoda-gauss.json`, `gauss-export.ndjson`, `nanoda-ctl/`).
