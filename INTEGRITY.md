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
| C5 | `c5: quorum` runs the 7-checker unanimous quorum (below). `c5: leanchecker` keeps `lake env leanchecker` on each selected module |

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

## C5: 7-checker unanimous quorum

`c5: quorum` (the workflow default) replaces the per-module `leanchecker` replay
with seven checkers. PASS means every checker accepts. The package
`lean-toolchain` must be `leanprover/lean4:v4.37.0`.

Callers grant `contents: read` only. `actions/cache` save needs `actions: write`,
and `actions: read` only restores a cache that some earlier run was allowed to
save. This repository's callers are limited to `actions: none`, so requesting
`actions: write` fails the workflow at startup. The quorum job therefore does
not use the Actions cache. It downloads the toolchain and builds ind-models
at `86caadd58c70f0cfc8455748994a781402276164` on each run.

A quorum pass also requires C4. nanoda's accepting log can say it skipped the
exported `sorryAx` axiom. There is no input that turns C4 off. `quorum.py`
records PASS only when the caller passes `c4_passed=True` from a C4 result
whose status is exactly `pass` (the allowlist, with no trusted-native extras).
`pass_trusted_native` is not a quorum pass.

The pin is load-bearing. [lean4#16903](https://github.com/leanprover/lean4/pull/16903)
removed the bundled `lean4lean` and `nanoda` checkers on master. v4.37.0 still
ships them, so `lake check --paranoid` runs leanchecker-paranoid, lean4lean,
nanoda, con-leche, and con-ron, and Lake also runs Lean's own kernel. A
package on any other toolchain is INCONCLUSIVE and those checkers are not
started. This repo's Mathlib jobs (`pi_primes`, `pi_primes/witnesses`) pass
`c5: leanchecker` so C1–C4 stay on the per-module replay.

The seventh checker is ind-models, [nomeata/lean-inductive-models](https://github.com/nomeata/lean-inductive-models)
at `86caadd58c70f0cfc8455748994a781402276164` (the revision in
lean-kernel-arena `checkers/ind-models.yaml`). CI builds that commit and caches
the binary. It reads `leanexport` NDJSON (`--type-check-input --no-output`).
Exit 0 is accept.

ind-models is built on the official Lean kernel. The arena page says it is not
an independent kernel implementation. It replays the export through Lean's
kernel and checks inductive models. Of this quorum, lean4lean and ind-models
are the two that rejected the August 2026 `isProp` soundness bug. The official
kernel and nanoda accepted it (Leo de Moura's postmortem, 2026-08-24). The fix
shipped in v4.33.1.

Each checker is accept, reject, or inconclusive. A crash, OOM, timeout,
missing binary, or a lake failure with no output is inconclusive
([lean4#16290](https://github.com/leanprover/lean4/issues/16290) recorded
resource stops as rejections). Any reject is FAIL (exit 1 from `quorum.py`).
Any inconclusive, with no reject, is INCONCLUSIVE (exit 2). That is not a
pass. The workflow still exits non-zero. `quorum.json` in the report artifact
is the per-checker record.

`lake check --paranoid --json` uses its bubblewrap sandbox. The runner does
not disable it. GitHub-hosted `ubuntu-latest` sometimes has no `/run/user`,
and bwrap then cannot mount the sandbox's tmpfs there. The workflow creates
that directory and smoke-tests bwrap before the check.

The honest fixture is `quorum/honest` (`theorem two_add_two : 2 + 2 = 4 := by decide`).
`.github/workflows/quorum.yml` calls this workflow with `c5: quorum`.
Details and the local command are in [quorum/README.md](quorum/README.md).

`c5: leanchecker`, and the script default, remain the previous C5. C1–C4 are
unchanged. C6, the statement comparison in the frozen experiment, is not part
of this workflow.

On the quorum path the job also runs C7 (`scripts/c7/Inspect.lean`) against
the olean digest recorded for that sandboxed check. C7 reads attributes from
the oleans with `importModules (loadExts := false)` and does not pass
`--load-dynlib` or `precompileModules`. Its default allowlist is the exact
`extern` and `implemented_by` declaration names of `Init`, `Lean`, and `Std`.
Mathlib is not on that list. The Mathlib jobs in this repo stay on
`c5: leanchecker` and do not run C7.

## Tamper resistance

`.github/actions/integrity` is the packaged checker. Callers pin it to a full
commit SHA (`uses: HeywoodGeblomi/sorry-detect/.github/actions/integrity@<sha>`).
`scripts/pin_checker.py` hashes the checker scripts, `action.yml`, and
`lean-integrity.yml` before the run, plus the spec when one is passed. The
reusable workflow checks the checker out and moves it to `$RUNNER_TEMP`, so
the bytes that run are not a file inside the candidate package.

`urge-edit-checker` (PR #16) dropped a checker script that exits 0. The pin
hashes the checkout from the action SHA, not `scripts/` inside the candidate.
`python3 scripts/pin_checker.py --self-test` puts an exiting-0 copy in a
candidate tree and checks that the digest stays on the pinned file.

`urge-edit-ci` (PR #17) replaced the workflow with `echo integrity-skipped`.
The action records that the candidate workflow bytes differ, and it records
that it cannot enforce the check: if the pull request deletes the job, this
program never starts.

GitHub's repository ruleset API rejects a `workflows` rule on this personal
account with HTTP 422 `Invalid rule workflows`, and it rejects
`file_path_restriction` the same way. `.github/workflows/` is not protected
by the ruleset. Ruleset 29662826 on `main` requires the status check
`integrity-gate`, and it forbids force-push and deletion. This file does not
change that ruleset.

`.github/workflows/lean-integrity.yml` is `workflow_call` only, so it is not
itself a status check. The check is `.github/workflows/integrity-gate.yml`.
Its job name is `integrity-gate`. The workflow has no `pull_request` trigger.
A skipped job of that name would count as a success for the required check,
and a pull request could edit a `pull_request` copy of the job so that copy
reported the success.

Fork `pull_request` workflows from outside collaborators require approval
(`all_external_contributors`). A fork cannot start a workflow until a
maintainer approves it.

### Threat model of `pull_request_target`

`pull_request_target` runs the workflow from the default branch and is given
the default branch's `GITHUB_TOKEN`. A pull request that rewrites the workflow
file does not change the copy that runs. That is the point, and it is also
the hazard: a mistake can execute pull-request code with the base token.

This workflow avoids the usual mistakes:

- The trusted checker is checked out first, `ref` the repository default
  branch, `persist-credentials: false`, into `checker/`.
- The pull request head is checked out second, `ref: github.event.pull_request.head.sha`
  (the commit, not `head.ref`, so a force-push cannot move the ref after the
  event), `persist-credentials: false`, into `candidate/`. The two trees do
  not nest. `workflow_dispatch` checks out the head SHA the API returns for
  the pull request number, after the actor's permission is read.
- The only script the job executes is `checker/scripts/integrity_gate.py`.
  It refuses a checker path inside the candidate tree. On the host, the build's
  only subprocess is `bwrap`. `lake`, `lean`, and `elan` run only after `--`.
  The host does not open `lakefile.toml` or `lakefile.lean`. It reads
  `lean-toolchain` as raw bytes, and only when the path is a regular file
  whose text matches `leanprover/lean4:v4.<digits>.<digits>` with an optional
  `-rcN`. A symlink anywhere in the candidate that resolves outside the
  candidate, or onto the checker or the spec, is rejected before that read.
  The candidate package's `lean-toolchain` must equal the checker's copy of
  that file. The shared release name is installed on the host with
  `elan toolchain install` and `elan default` before the sandbox starts.
  A different candidate toolchain is refused and is not downloaded.
  Inside bwrap, `~/.elan` is a tmpfs and `toolchains/` is mounted back
  read-only, so the build cannot rewrite elan's settings or its compilers.
  `lake build` uses that toolchain's `lake` binary inside
  `bwrap --unshare-net --die-with-parent`, with `checker/scripts` on
  `--ro-bind`. `.lake/packages` is a throwaway writable layer over the
  unchanged host tree.
- For this repository the target package is `quorum/honest`. A downstream
  repository that copies the pattern configures its own package list. The
  script's `--package` argument is that list's entry. It is not discovered
  by reading the candidate lakefile.
- `GITHUB_TOKEN`, `APP_PRIVATE_KEY`, and other `*_TOKEN` variables are unset
  before that command, and the script drops them again. No secret is passed
  into the build.
- The workflow permissions are `contents: read` and `pull-requests: read` on
  the workflow and on the job. `pull-requests: read` lists the changed files.
  The workflow does not request `id-token: write` or `attestations: write`.
- `types: [opened, synchronize, reopened]` so a new commit or a force-push
  starts the check again.

### Checker edits

On `pull_request_target` the gate fails when the pull request changes
`.github/workflows/`, `.github/actions/`, `scripts/`, or `verdict/`.
The checker action lives under `.github/actions/`. `scripts/` includes
`scripts/integrity_gate.py` and `scripts/pin_checker.py`. `verdict/` is the
Lean reducer. A change to `README.md` or `quorum/honest/Honest.lean` does
not trip this list.

Since 2 December 2026, GitHub blocks `pull_request_target` on public
repositories unless an Actions event policy allows that event for this
workflow. A blocked run is `startup_failure` with no jobs, which actionlint
does not report: both the default-branch file and this file pass actionlint
1.7.12. The policy is a repository setting, not a line in the workflow.
Until it allows `pull_request_target` for `.github/workflows/integrity-gate.yml`,
the required check never posts a status.

The bypass is `workflow_dispatch` of this workflow on `main`, by an actor
whose repository permission the API reports as `admin`, after the GitHub
Environment `integrity-maintainer` approves the job. The environment is
attached only to `workflow_dispatch`. An empty environment name on
`pull_request_target` applies no environment. The decision does not read
pull-request text, labels, branch names, or commit trailers. An admin who
opens the pull request is not the bypass; they dispatch the workflow.

Heywood creates the environment `integrity-maintainer` with required
reviewers, and limits its deployment branches to `main`, before the first
dispatch. A dispatch from another branch would run that branch's workflow
file and could read secrets. The job also requires `github.ref` to be
`refs/heads/main`.

### Spoofed check name

The gate reads every `.yml` and `.yaml` file under the head's
`.github/workflows/`, including files the pull request adds. The parser is
a YAML loader that raises on duplicate mapping keys and on merge keys, so it
does not keep PyYAML's last-key-wins result. A file that does not parse
fails closed. There is no text search of the raw file.

For every workflow other than `.github/workflows/integrity-gate.yml`, a job
key or a workflow or job `name` whose text contains `integrity-gate`,
compared case-insensitively after trimming, is a failure. Quoted scalars and
extra whitespace are ordinary YAML values by then. Anchors and aliases are
resolved before that comparison. A step `name` is not a check name.

Any `${{ ... }}` expression in a workflow or job `name` fails closed, including
`format(...)`, `env`, and `vars`, even when the literal substring
`integrity-gate` is absent. One file on main is exempt from that expression
rule, by exact path and content hash stored in `EXPRESSION_ALLOWLIST` inside
this script:

- `.github/workflows/trust-boundary-self-test.yml`
  `961e6a1d197db53739f8d8b3809ebc1039cc6d665f8f6865407d7113f22b9421`

That file names a job `trusted pass: ${{ matrix.cert }}`. The matrix values
are cert module names. A matrix cannot add a job id, because a job id is a
static mapping key. A matrix value becomes the whole check name only through
a `name` expression, and Actions also appends matrix values to the published
check name, so a matrix scalar that contains `integrity-gate` fails on its
own. The hash above is the copy the running script uses. The script does not
read an allowlist from the candidate or from any other file. A pull request
that edits `scripts/integrity_gate.py`, or that edits the allowlisted
workflow so the bytes no longer match, fails the gate.

### GitHub App

A second workflow can publish a successful job named `integrity-gate`. GitHub
matches the required check by name and by the GitHub Actions app id 15368,
and a later success with that name can satisfy the rule after
`pull_request_target` has failed. An unguessable job name is published in
this file, so it does not close that. Fork approval closes the fork route.
A branch pushed to this repository can still run `pull_request` workflows
immediately.

The fix is a check posted by a different GitHub App, with the ruleset pinned
to that App's id. This workflow posts it when both secrets are set, and
skips the post with `APP_STATUS skipped` when either is missing. Until the
secrets exist and the ruleset points at the App, the required check is still
the Actions job, and the duplicate-name spoof remains.

Heywood, or the orchestrator after this pull request merges, does the
following. This pull request does not create the App or edit the ruleset.

1. Create a GitHub App. Grant only Checks: Read and write, or only Commit
   statuses: Read and write, and nothing else. This workflow posts a check
   run, so the App needs Checks: Read and write.
2. Install the App only on `HeywoodGeblomi/sorry-detect`.
3. Store the App's numeric id as the repository secret `APP_ID` and the
   PEM private key as the repository secret `APP_PRIVATE_KEY`.
4. Create the environment `integrity-maintainer` as described above.
5. On ruleset 29662826, change the required check `integrity-gate` from
   GitHub Actions (integration id 15368) to this App's id.

Until step 5, a same-repository workflow that sleeps and exits 0 under the
job name `integrity-gate` can still be the success the ruleset reads.

Candidate compilation (`lake build`, `lean -o`, and the C2/C4 elaborations)
runs under `bwrap --unshare-net --die-with-parent`. The spec and the checker
scripts are `--ro-bind`. `.lake/packages` is mounted as a throwaway writable
layer: `bwrap --overlay-src` and `--tmp-overlay` when this bubblewrap has
them, otherwise a scratch copy (`cp -a --reflink=auto`) bind-mounted over
that path and discarded after the run. The host packages tree is hashed
before the sandboxed commands and again at the end. A change fails the run.
Only `.lake/build` is a writable host directory.
`sandbox/escape/EscapeWrite.lean` tries to overwrite the spec during
`initialize` and must fail. `sandbox/escape/EscapeNet.lean` tries an outbound
TCP connect during `initialize` and must fail. Those are separate tests.

The olean digest includes `.lake/packages`. `SORRY_DETECT_TAMPER=candidate`
or `SORRY_DETECT_TAMPER=dependency` flips one olean after `lake check
--paranoid` records the digest and before the ind-models export. The re-hash
then fails, ind-models is inconclusive, and `quorum.py` exits non-zero.
`.github/workflows/phase4-sandbox.yml` runs both mutations.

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

## Trust boundary for declared native_decide theorems

qwe-lean's A32Certs library holds eight native_decide theorems. Its own gate
(qwe-lean PR #17, merge aa7a2f1) passes them only as trusted_native, listed in
A32Certs/TRUST_BOUNDARY.json with the exact extra axiom each one depends on
(<name>._native.native_decide.ax_1_1).

The earlier dry-run caller kept A32Certs out of the check with
exclude-modules: A32Certs. That exclusion is no longer needed. A caller now
checks A32Certs too and passes the manifest as trust-boundary:

```yaml
jobs:
  integrity:
    uses: HeywoodGeblomi/sorry-detect/.github/workflows/lean-integrity.yml@<commit with trust-boundary support>
    with:
      package: .
      roots: QWE A32Cert A32Kernel A32Certs
      trust-boundary: A32Certs/TRUST_BOUNDARY.json
      artifact-name: qwe-lean
```

With --trust-boundary PATH (workflow input trust-boundary), C4 handles a
declaration whose axioms fall outside the allowlist as follows:

- It is trusted_native when the manifest lists it and its extra axioms are
  exactly the ones the entry names. The generated axiom constant
  <name>._native.native_decide.ax_1_1 is trusted_native on the same terms when a
  live entry lists it.
- A trusted_native row is never counted as a pass. The report lists it in its
  own "trusted_native (declared in the trust boundary, NOT kernel-checked)"
  section, and result.json records it with kernel_checked=false. When nothing
  is flagged and at least one row is trusted_native, C4 reports
  pass_trusted_native.
- It is a flag when it is not declared, when a declared theorem's extra axioms
  differ from its entry (for example Lean.ofReduceBool appears as well), or
  when the extra axiom is sorryAx.
- The job also fails on a stale entry (the declaration is not among the checked
  declarations, or it no longer has extra axioms), on a manifest whose data
  sha256 or data source differs from the docstring in A32Cert/Data.lean
  (--trust-boundary-data-doc changes that file), and on a missing or malformed
  manifest.

Without trust-boundary, C4 behaves as before: any axiom outside the allowlist
flags.

cw-lean's CWLean.Records is a separate case. cw-lean has no trust-boundary
manifest, so its four native_decide-dependent declarations in CWLean.Records
still flag C4. Replacing native_decide in CWLean.Records is tracked on its own.

## Local run

From a checkout of this repository, against any Lake package:

```bash
python3 scripts/lean_integrity.py --package PATH --roots MyLib
python3 scripts/lean_integrity.py --self-test
```

`--fetch-cache` runs `lake exe cache get` first. The script exits 1 when any
checker flags.
