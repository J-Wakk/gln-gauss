# Shared context for every agent working under `Gauss/`

## Project

Formalize in Lean 4 that infinitely many primes `p` have 10 as a primitive root mod `p`:

```lean
theorem Gauss.infinite_full_reptend_primes :
    {p : ℕ | p.Prime ∧ orderOf (10 : ZMod p) = p - 1}.Infinite
```

The argument is Hooley's 1967 proof of Artin's conjecture under GRH, in the simplified form fixed
in `Gauss/BLUEPRINT.md` (read the sections relevant to you; it is the source of truth for the
mathematics).  GRH comes from the gln repository we live in
(`GaussianFoundations.Main.hecke`).  The final statement uses only Mathlib definitions, so if it
compiles with only the axioms `[propext, Classical.choice, Quot.sound]` it is a theorem.

## Environment (Windows, Git Bash)

* Repo root: `Z:\DevelopmentMisc\MATHS\gln` (in Bash: `/z/DevelopmentMisc/MATHS/gln`), branch `gauss`.
* Toolchain `leanprover/lean4:v4.34.1`; Mathlib pinned at `d13f23b7…`, sources in
  `.lake/packages/mathlib/Mathlib/`.  **Mathlib and Lean here are newer than your training data:
  names and tactics have moved.  Grep the sources before assuming a lemma name.**
* Put elan on the PATH in every Bash call: `export PATH="$HOME/.elan/bin:$PATH"`.
* Check a file (does not write build products, safe to run concurrently):
  ```bash
  cd /z/DevelopmentMisc/MATHS/gln && export PATH="$HOME/.elan/bin:$PATH" && lake env lean Gauss/Your/File.lean
  ```
  Exit code 0 with no `declaration uses 'sorry'` warning means the file is done.  Importing Mathlib
  takes ~20–40 s per run, so batch your experiments (several `example`s / `#check`s per run).
* Scratch files: create them under `Gauss/scratch/<your-agent-name>/` (git-ignored) and check them
  with `lake env lean`; scratch files may import the already-built modules.  Delete them when done.
* The modules you import are already built.  **Do not run `lake build` with no arguments, never
  build all of gln, and do not run `lake exe cache`/`lake update`/`lake clean`.**  If you add a
  helper module of your own (`Gauss/<YourArea>/Helper.lean`) you may build exactly that module with
  `lake build Gauss.<YourArea>.Helper`.  If you need a gln/Mathlib module that is not yet built,
  building that single module is fine.
* Many agents share this working tree at the same time.  **Edit only the file(s) you own** (plus
  helper files you create next to them).  Never edit `Gauss/Weights.lean`, `Gauss/Ranges.lean`,
  `Gauss/Kummer/Defs.lean`, another agent's file, `lakefile.toml`, or any existing gln file.
* **Do not run any git command that writes** (`add`, `commit`, `checkout`, `stash`, `reset`, …).
  The orchestrator commits your files.  Read-only git (`status`, `diff`, `log`, `grep`) is fine.
* Long proofs: keep `set_option maxHeartbeats` raises local (`set_option maxHeartbeats 400000 in`).

## Hard rules

* No new `axiom`, no `native_decide`, no `implemented_by`, no `unsafe`, no `@[extern]`, no
  `debug.skipKernelTC`, no environment-modifying metaprograms, no `opaque`.
* `sorry` is allowed only where the stub already has it, and only until you replace it.
  Do not leave any `sorry` (and no `admit`) in your files when you report done.
* **Do not change the statement of any stub theorem** (name, binders, hypotheses, conclusion).
  You may add helper lemmas above it.  If a stub is false or unprovable as stated, stop, append a
  short counterexample or explanation to `Gauss/ISSUES.md` (append only), and report it in your
  final message.  Do not weaken it silently.
* You may rely on the *statements* of other agents' stub theorems (they are `sorry` for now, which
  makes your `#print axioms` show `sorryAx` until they land — that is expected; report it).
* Before claiming done: `lake env lean <your file>` exits 0 with no warnings about `sorry`;
  `grep -n "sorry\|admit\|native_decide\|axiom" <your files>` is empty; and
  `#print axioms <your main theorem>` (in a scratch file) shows only
  `propext, Classical.choice, Quot.sound` (plus `sorryAx` only if you depend on another agent's
  unfinished stub).
* Prefer existing Mathlib and gln lemmas.  Search first (`grep -rn`, `exact?`, `apply?`,
  `rw?`, `simp?`) before proving anything from scratch.

## Key gln names (verified in the source)

* `GaussianFoundations.Main.hecke : GaussianFoundations.Statement.RiemannHypothesis`
  (`GaussianModel/Foundations/RiemannHypothesisAndCodes.lean`; definition in
  `GaussianModel/Foundations/Statement/HeckeRiemannHypothesis.lean`).
* `NumberField.RiemannHypothesis F : Prop := ∀ s, dedekindXi F s = 0 → s.re = 1/2`,
  `NumberField.entireZeta`, `dedekindXi_eq_zero_iff`, `entireZeta_ne_zero`,
  `entireZeta_eq_mul_exp`, `RiemannHypothesis.norm_iteratedDeriv_logDeriv_entireZeta_le`
  (`ForMathlib/LFunction/Dedekind/Zeros.lean`).
* `NumberField.dedekindXi`, `dedekindXi_eq`, `dedekindXi_one_sub`,
  `exists_entire_completed_dedekindZeta`, `norm_dedekindXi_sub_le`
  (`ForMathlib/LFunction/Dedekind/Completed.lean`).
* `NumberField.vonMangoldt F n`, `vonMangoldt_le`, `isBigO_vonMangoldt`
  (`ForMathlib/LFunction/Dedekind/VonMangoldtFunction.lean`).
* `LSeries.smoothedCount`, `LSeries.hasSum_smoothedCount_and_iteratedDeriv_eq`,
  `NumberField.RiemannHypothesis.abs_smoothedCount_sub_one_le`
  (`ForMathlib/LFunction/Artin/Chebotarev.lean`) — the template for the analytic input.
* `NumberField.ActsAsPow`, `exists_actsAsPow`, `frobeniusVonMangoldt`,
  `sum_frobeniusVonMangoldt` (`ForMathlib/LFunction/Artin/Frobenius.lean`).
* `norm_iteratedDeriv_logDeriv_le`, `MeromorphicOn.eq_of_eqOn_one_lt_re`
  (`ForMathlib/Complex/Holomorphic/LogDerivBound.lean`).
* gln files start with the command `later_mathlib` (opens `GeneralLemmas`, raises instance
  heartbeats).  Use it in files that import gln modules if instance search struggles, and
  consider `set_option maxSynthPendingDepth 3` as gln does.

## Final report (your last message)

State: (1) done / not done; (2) the output of the final `lake env lean` run and of
`#print axioms` on your main theorem(s); (3) the files you created or changed; (4) anything you
could not prove, any doubt about a statement, anything filed in `ISSUES.md`.  Be factual: an
honest "not finished, stuck at X" is far more useful than an optimistic summary.
