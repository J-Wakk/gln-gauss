# Build record

Machine: Windows 11, 24 logical CPUs, 63 GB RAM. Toolchain `leanprover/lean4:v4.34.1` (elan 4.5.0),
Mathlib `d13f23b7…` from `lake exe cache get` (8908 files). gln at upstream `9924a353b`.

## Import closure (gln modules only; everything also imports Mathlib)

| Root module | gln modules | lines |
|---|---|---|
| `GaussianModel.Foundations.RiemannHypothesisAndCodes` | 649 | 89,110 |
| `ForMathlib.LFunction.Artin.Chebotarev` | 199 | 30,792 |
| union | 848 | 119,902 |

## Build of both roots

`lake build GaussianModel.Foundations.RiemannHypothesisAndCodes ForMathlib.LFunction.Artin.Chebotarev`
with `LEAN_NUM_THREADS=16`: exit 0, 9771 jobs, **wall 1814 s (30 min), peak 50.3 GiB RSS** summed
over 18 concurrent lean/lake processes. No errors.

## Axiom gate

```
'GaussianFoundations.Main.hecke' depends on axioms: [propext, Classical.choice, Quot.sound]
'GaussianFoundations.Main.hecke_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'GaussianFoundations.Main.riemann' depends on axioms: [propext, Classical.choice, Quot.sound]
'NumberField.RiemannHypothesis.abs_smoothedCount_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'NumberField.sum_frobeniusVonMangoldt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A text scan of the 848-module closure finds no `axiom`, `sorry`, `admit`, `native_decide`,
`implemented_by`, `unsafe`, `extern`, `opaque`, `modifyEnv`, `addDecl`, `initialize` or `run_cmd`;
only 24 tactic `macro`s, 4 tactic `syntax` declarations and 2 local `elab "if_missing"` commands.
`#print axioms` is not an external kernel replay; that is the auditor's job (lean4checker).

## Gauss library

`lake build Gauss` (stubs + finished modules): ~100 s on top of the above.
The only change to an existing gln file is the `[[lean_lib]] name = "Gauss"` block appended to
`lakefile.toml`.
