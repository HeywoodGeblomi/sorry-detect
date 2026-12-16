# 7-checker unanimous quorum

C5 can run seven checkers and accept only when every one of them accepts.
The pin is `leanprover/lean4:v4.37.0` (`quorum/honest/lean-toolchain`).

That pin is load-bearing. [lean4#16903](https://github.com/leanprover/lean4/pull/16903)
(merged 2026-11-30) stops shipping the bundled `lean4lean` and `nanoda`
checkers on master until they catch up with the kernel renovation. v4.37.0,
published 2026-12-14, still runs all five external checkers from
`lake check --paranoid`, plus Lean's own kernel. The quorum does not follow
nightlies. A package on any other toolchain is INCONCLUSIVE and the checkers
are not started.

| # | Checker | How it runs |
|---|---|---|
| 1 | `lean-kernel` | Lean's own kernel, Lake's "Lean default" (`leanchecker --from-export`) |
| 2 | `leanchecker-paranoid` | `lake check --paranoid` |
| 3 | `lean4lean` | `lake check --paranoid` |
| 4 | `nanoda` | `lake check --paranoid` |
| 5 | `con-leche` | `lake check --paranoid` |
| 6 | `con-ron` | `lake check --paranoid` |
| 7 | `ind-models` | `lean-inductive-models --quiet --type-check-input --no-output "$IN"` |

`ind-models` is [nomeata/lean-inductive-models](https://github.com/nomeata/lean-inductive-models)
at `86caadd58c70f0cfc8455748994a781402276164`, the revision in
[lean-kernel-arena `checkers/ind-models.yaml`](https://github.com/leanprover/lean-kernel-arena/blob/master/checkers/ind-models.yaml).
`$IN` is `leanexport` NDJSON. Exit 0 is accept, exit 1 is reject, exit 2 is
the arena's decline and is inconclusive here. CI builds that commit and caches
the binary (`scripts/build_ind_models.sh`).

ind-models is built on the official Lean kernel. The
[arena page](https://arena.lean-lang.org/checker/ind-models/) says it is not an
independent kernel implementation: it replays the export through Lean's kernel
and checks a model of each inductive. Of this quorum, **lean4lean** and
**ind-models** are the two that rejected the August 2026 `isProp` soundness
bug. The official kernel and nanoda accepted it (Leo de Moura,
[postmortem, 2026-08-24](https://leodemoura.github.io/blog/2026-8-24-postmortem-for-the-kernel-soundness-bug-hunt/)).
The fix shipped in v4.33.1.

## Verdict

Each checker is `accept`, `reject`, or `inconclusive`. A crash, OOM, timeout,
missing binary, skipped step, or a `lake check` failure with no output is
inconclusive. [lean4#16290](https://github.com/leanprover/lean4/issues/16290)
reports that resource stops were printed as rejections; Lake's JSON has no
exit code for a kernel, so an empty failure is not counted as a reject.

| Verdict | When | Exit |
|---|---|---|
| PASS | all 7 accept, the bubblewrap sandbox ran, and the toolchain pin matches | 0 |
| FAIL | any checker rejects | 1 |
| INCONCLUSIVE | any checker is inconclusive, or the sandbox or the pin was not observed, and nothing rejected | 2 |

INCONCLUSIVE is not a pass. `python3 scripts/quorum.py --self-test` locks that in.

`lake check` is invoked as `lake check --paranoid --json`, with its bubblewrap
sandbox. On a machine where `/run/user` does not exist, bwrap fails with
`Can't create file /run/user` because `/` is mounted read-only. Creating that
directory lets the sandbox start. The CI job on `ubuntu-latest` does that and
then runs the real check. The sandbox is not disabled.

The six Lake checkers build and export inside that sandbox. ind-models then
reads a second `leanexport` of the same modules (`LAKE_CHECK_EXPORT=1 lake check`),
because Lake deletes the sandboxed export after the kernels finish. The second
export is how the NDJSON is kept for `$IN`.

## Honest fixture

`quorum/honest` is one kernel-reduced proof, `two_add_two : 2 + 2 = 4`.
The reusable workflow runs it with `c5: quorum` from
`.github/workflows/quorum.yml`. The per-checker results are the `quorum.json`
artifact.

A local run with the bubblewrap sandbox active (`sandboxed: true`) accepted
on all seven checkers. C4 reports that the theorem uses no axioms. nanoda's
accepting log says it skipped the exported `sorryAx` axiom, which the prelude
contains. The export is `leanexport` format 3.1.0. ind-models built from
86caadd (Lean v4.35.0-rc3) accepts that v4.37.0 export on this fixture.

```bash
bash scripts/build_ind_models.sh
python3 scripts/lean_integrity.py --package quorum/honest --c5 quorum \
  --ind-models "$IND_MODELS_BIN" --ind-models-src "$IND_MODELS_SRC" \
  --report-dir /tmp/quorum-report
```

`scripts/quorum.py` is the kernel half. It does not record PASS on its own.
PASS is recorded only when C4's status is `pass` and that result is handed
in as `c4_passed`. nanoda can accept while logging that it skipped `sorryAx`;
C4 is what rejects that axiom. There is no flag that turns C4 off.

## What stays on the previous C5

C1–C4 are unchanged. C6, the frozen statement-hash comparison, is unchanged.
`pi_primes` and `pi_primes/witnesses` pass `c5: leanchecker`: replaying Mathlib
through the six external kernels is outside this check (export size and
lean4#16290). The script default is still `leanchecker`, so the trust-boundary
dry run keeps the per-module replay.

## Build-state binding

`scripts/quorum.py` hashes every candidate `.olean` after the sandboxed
`lake check --paranoid` and again after `LAKE_CHECK_EXPORT=1 lake check`.
The two digests have to match, and the file count has to be non-zero, or
ind-models is inconclusive and the quorum does not pass. C7 is then run on
that same digest (`scripts/lean_integrity.py` passes it through). C7 does not
rebuild the package. A tree that changed between the passes fails the job.

`python3 scripts/build_state.py` mutates one olean in a temporary tree and
checks that the digest changes. Dependency oleans under `.lake/packages` are
not part of the hash.
