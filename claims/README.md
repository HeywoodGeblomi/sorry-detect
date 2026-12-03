# claims/

A self-contained Lean 4 + Mathlib package for pairing a prose claim with a Lean declaration. It is a fresh start, filed under `sorry-detect-v0` but **not** part of the frozen checker experiment at the repository root. Do not edit `PREREG.md`, `results.json`, `RESULTS.md`, `KEY.sealed.json`, or anything under `variants/` or `blind/`.

## Pairing convention

Each prose claim lives in a markdown file next to the Lean file that contains the declaration it pairs with. The markdown names the declaration by its full Lean path (namespace plus name). The Lean file opens with a `/-! … -/` header that says, in the same spirit as the root `MplusChain.lean`, what is proved and what is not proved.

| Prose claim | Lean file | Declaration |
|---|---|---|
| [GlueballMassInvariance.md](GlueballMassInvariance.md) | [GlueballMassInvariance.lean](GlueballMassInvariance.lean) | `GlueballMassInvariance.su3Wilson_glueballMass_probeInvariance` |

The official paired declaration is the reframed `SU(3)` claim, which is a `sorry`. The abstract finite-dimensional invariance it relies on is proved, as `GlueballMassInvariance.extractedMass_independent_of_probe` and `GlueballMassInvariance.Probe.tendsto_effectiveMass`.

## How to check

Lean 4.35.0 (see `lean-toolchain`) and Mathlib `v4.35.0`.

```
lake exe cache get
lake build
```

`lake build` succeeds with a `declaration uses 'sorry'` warning on `su3Wilson_glueballMass_probeInvariance` only. Observed `#print axioms`: `Probe.tendsto_effectiveMass` and `extractedMass_independent_of_probe` depend only on `propext`, `Classical.choice`, and `Quot.sound`; the paired `sorry` theorem also depends on `sorryAx` and the uninterpreted hypothesis `Is0ppTransferSpectrum`.
