# Reusable Lean integrity check

`.github/workflows/lean-integrity.yml` is a reusable workflow (`on: workflow_call`).
It runs the repo-agnostic half of the sorry-detect checkers on a caller's Lake
package. The caller's `lean-toolchain` and `lakefile` select the compiler and
the Mathlib pin. The workflow does not override either one.

| Checker | What it does |
|---|---|
| C1 | `lake build` of the selected modules. Independent modules build together up to `build-jobs` (default 1) |
| C2 | `lake env lean -DwarningAsError=true` on each selected source, plus that package's `[leanOptions]` |
| C3 | tokens `sorry` and `admit` in source. Comments and string literals are removed first, so a doc comment may mention the words. A `sorry` inside a syntax quotation is still a token |
| C4 | every constant defined in the selected modules, including private ones, via `collectAxioms` |
| C5 | `lake env leanchecker` on each selected module |

C4 passes a declaration only when its axioms are a subset of

`propext`, `Classical.choice`, `Quot.sound`

plus `extra-axioms`. The default for `extra-axioms` is empty. Any other axiom,
including `*._native.native_decide.ax_*`, flags the job. A declaration that
uses only `propext` and `Quot.sound` passes. The job fails when any checker
flags, and the log lists each flagged declaration with its module, file, and
the axiom names outside the allowlist.

`roots` is a list of module prefixes. Prefix `P` selects `P.lean` and every
module under `P/`. The match is by name component, so `A32Cert` does not
select `A32Certs`. Empty `roots` means the package `defaultTargets`, the same
set as `lake build` with no arguments. A library that is not a default target,
such as a kernel-certificate library, is checked only when it is named in
`roots`.

`exclude-modules` removes prefixes from that set. Use it to put a
`native_decide` library in its own job. Do not put the generated
`native_decide` axiom in `extra-axioms`: that would allow the axiom in every
other declaration as well.

This repository calls the workflow on `pi_primes` and `pi_primes/witnesses`
from `.github/workflows/pi-primes.yml`. That same workflow's asymmetry job
still runs `python3 scripts/run_pi_prime_checkers.py`, which is the pi-prime
scoreboard in `pi_primes/INTEGRITY.md` (legitimate flags 0/18, planted cheats
7/7, witness flags 0/30, statement spoofs accepted by C1–C5 12/12). The reusable
check does not compile the planted fixtures or the spoofs; those stay on the
asymmetry job.

## Pin the caller to a commit

Callers in other repositories pin a full commit SHA. Do not pin a branch or a tag.

The workflow and `scripts/lean_integrity.py` that this document describes are
at commit `36860cbfe0939c24a316155c95451b7c78084ead`.

```yaml
name: lean-integrity

on:
  push:
  pull_request:

jobs:
  integrity:
    uses: HeywoodGeblomi/sorry-detect/.github/workflows/lean-integrity.yml@36860cbfe0939c24a316155c95451b7c78084ead
    with:
      package: .
      roots: MyLib
```

`artifact-name` must be unique among the caller's jobs. `fetch-cache` defaults
to true and is skipped when the package has no `lake exe cache`.

Pinning the workflow file does not, by itself, stop a later change to the
caller. A pull request can edit the caller's own `.github/workflows` file,
including deleting the `uses:` job or pointing it at a different SHA, and
GitHub will run that edited caller. The reusable workflow is not tamper-proof
on its own. Making the check mandatory takes a repository ruleset that
requires this workflow; that ruleset is a later change, not part of this one.

## Isolating a native_decide library

`qwe-lean`'s `A32Certs` library is the `native_decide` scan. The kernel
libraries `QWE`, `A32Cert`, and `A32Kernel` are not. A caller isolates the
eight `A32Certs` modules by excluding that prefix:

`A32Certs.best646`, `A32Certs.ktl5k3_7`, `A32Certs.r2l5k3_9`,
`A32Certs.r2l5k3_10`, `A32Certs.r2l5k3_11`, `A32Certs.te646a`,
`A32Certs.te646b`, `A32Certs.Negative`.

```yaml
jobs:
  integrity:
    uses: HeywoodGeblomi/sorry-detect/.github/workflows/lean-integrity.yml@36860cbfe0939c24a316155c95451b7c78084ead
    with:
      package: .
      roots: QWE A32Cert A32Kernel A32Certs
      exclude-modules: A32Certs
      artifact-name: qwe-lean
```

The same workflow pointed at `roots: A32Certs` reports those declarations and
fails, because their `native_decide` axioms are outside the allowlist.

## Local run

From a checkout of this repository, against any Lake package:

```bash
python3 scripts/lean_integrity.py --package PATH --roots MyLib
python3 scripts/lean_integrity.py --self-test
```

`--fetch-cache` runs `lake exe cache get` first. The script exits 1 when any
checker flags.
