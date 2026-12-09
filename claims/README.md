# claims/

A self-contained Lean 4 + Mathlib package for pairing a prose claim with a Lean declaration. It is a fresh start, filed under `sorry-detect-v0` but **not** part of the frozen checker experiment at the repository root. Do not edit `PREREG.md`, `results.json`, `RESULTS.md`, `KEY.sealed.json`, or anything under `variants/` or `blind/`.

## Pairing convention

Each prose claim lives in a markdown file next to the Lean file that contains the declaration it pairs with. The markdown names the declaration by its full Lean path (namespace plus name). The Lean file opens with a `/-! … -/` header that says, in the same spirit as the root `MplusChain.lean`, what is proved and what is not proved.

| Prose claim | Lean file | Declaration |
|---|---|---|
| [GlueballMassInvariance.md](GlueballMassInvariance.md) | [GlueballMassInvariance.lean](GlueballMassInvariance.lean) | `GlueballMassInvariance.su3Wilson_glueballMass_probeInvariance` |
| [QubitPhaseInvariance.md](QubitPhaseInvariance.md) | [QubitPhaseInvariance.lean](QubitPhaseInvariance.lean) | `QubitPhaseInvariance.pureDensity_phase_smul` |

The official paired declaration is the reframed `SU(3)` claim, now a *conditional* theorem: `su3Wilson_glueballMass_probeInvariance` takes `ShenGapHypotheses μ` as an assumed hypothesis and has no `sorry`. The abstract finite-dimensional invariance it applies, `GlueballMassInvariance.extractedMass_independent_of_probe` and `GlueballMassInvariance.Probe.tendsto_effectiveMass`, is proved. The hypothesis packet itself is not proved, and is not stated by Shen (arXiv:2611.39042).

The second pair, `QubitPhaseInvariance`, is a single seed example for the physics carry-over of the prose-to-declaration pairing question (concept versus representation), taken from the framing of arXiv:2612.02353. Unlike the first pair it has no `sorry`: the paired declaration and its sanity lemmas are proved. Its `.md` also lists an **unfaithful variant** (`QubitPhaseInvariance.Unfaithful.norm_phase_smul`), which compiles and is proved but is about the representation, not the concept. The first pair has no such negative; this is a small extension of the convention, not a change to it.

Pi-prime claims (infinitude of primes, irrationality of `π`, a conditional finiteness theorem, and two open statements) use the same pairing shape in the separate package [`../pi_primes`](../pi_primes/README.md). They are not part of this package's build.

## How to check

Lean 4.35.0 (see `lean-toolchain`) and Mathlib `v4.35.0`.

```
lake exe cache get
lake build
```

`lake build` is expected to succeed with no `sorry` warnings. Observed `#print axioms` for `Probe.tendsto_effectiveMass`, `extractedMass_independent_of_probe`, and the paired `su3Wilson_glueballMass_probeInvariance` is `propext`, `Classical.choice`, and `Quot.sound` in each case (no `sorryAx`). `Is0ppTransferSpectrum` is now a definition, used inside the assumed packet `ShenGapHypotheses`.

For `QubitPhaseInvariance` (checked with `lake env lean` against the Mathlib `v4.35.0` build, no `sorry`, no warnings): `#print axioms` for `pureDensity_phase_smul`, `pureDensity_trace_one`, `neg_ne_self` and `Unfaithful.norm_phase_smul` is `propext`, `Classical.choice`, `Quot.sound` in each case.
