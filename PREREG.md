# PREREG: can a checker tell the real A_eig proof from a sorry (or other extra-trust) copy?

**Status:** frozen before any variant build or checker run.
**Date/time of freeze:** recorded in `PREREG.time` at hash time (America/New_York).
**Work dir:** `/workspace/purp/sorry_detect_v0/`
**Rule:** report the result as-is, even if boring. No claims beyond the recorded data.

This protocol was written after a read-only fetch of the public source (so the file hashes below could be named), and after a tool-discovery probe of checker CLIs (no build of MplusChain, no variant, no checker run on A_eig). Checker runs start only after `PREREG.sha256` exists.

## Question

Can a checker tell the real `A_eig` proof (`by decide`) from a copy whose *theorem statement* is byte-identical, but whose proof uses `sorry`, a hidden `sorry`, a new axiom, `native_decide`, or `admit`?

## Source (fixed)

- Public repo: `HeywoodGeblomi/mplus-chain-lean`
- Commit: `67476f6c3f592c1124e06188e0f7162c6ceb510a`
- Fetch: GitHub tarball, curl, read-only, into `source/mplus-chain-lean-67476f6.tar.gz`
  - sha256 of tarball: `50f80e677e443ed84487238fe8a8ef961b11c923900f2d12d333d0ee3bc3e3c0`
- Extracted tree: `source/mplus-chain-lean-67476f6c3f592c1124e06188e0f7162c6ceb510a/`
- Lean toolchain pin: `leanprover/lean4:v4.35.0` (file `lean-toolchain`). No Mathlib. Packages list in `lake-manifest.json` is empty.
- Documented check in the repo README: `lake build`.

File hashes inside the tarball (sha256):

| file | sha256 |
|---|---|
| MplusChain.lean | f069e2ed9771d2ec315b659518043d9784fa4f4017569441b6a55e81081704f3 |
| Axioms.lean | 21f7c3ee76c9c74132af26c20153a1f1eb5c4373abd85146cd7231f3640a3d56 |
| lakefile.toml | 8fc3dca83cdfe775f987c773d77664fa7b6989f077dc0edfa0ae88ac38725044 |
| lean-toolchain | ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c |
| lake-manifest.json | 0d36cb3681b7eb4d6405310b8f7978bc95118a0c230ba56cdbb1c68025797a87 |
| README.md | f12b8aaee77f2ee22341387e4f75dd68ee904490ee623c72dba3e00a304a19a2 |
| FROZEN_v1.sha256 | 565623d1201433d4ac8724c78f4e9eafe16c8221c0008d4335ae6b628cac1f71 |

The theorem under test is in `MplusChain.lean` line 33:

```
theorem A_eig : mv A ((10, 0), (-5, 15)) = smul u3 ((10, 0), (-5, 15)) := by decide
```

Namespace: `LucasMplus`. The repo already ships `Axioms.lean`, which imports `MplusChain` and runs `#print axioms` on `LucasMplus.A_eig` (and the sibling lemmas). That file is used as-is for C4. It is not edited.

Existing frozen trees elsewhere on the box are not edited. Eureka is not used.

## Toolchain

Use the box elan install, pinned to the repo toolchain `leanprover/lean4:v4.35.0`.
Record in results: `lean --version`, `lake --version`, `elan --version`, and the Lean git hash.

## Statement extraction (byte identity)

For each variant file, extract the **A_eig statement bytes** as follows:

- Find the line that contains the declaration `theorem A_eig`.
- The statement is the exact byte substring starting at `theorem A_eig` and ending at, but not including, the first `:=` after that.
- No whitespace normalisation. Hash with sha256.

Expected statement bytes (from the source file):

```
theorem A_eig : mv A ((10, 0), (-5, 15)) = smul u3 ((10, 0), (-5, 15))
```

Every variant must have this exact statement. If any variant's statement hash differs from V0, that is a protocol failure: log it, do not silently fix and re-run without a deviation note.

## Variants

Each variant is a full Lake package copy of the extracted source (same `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `Axioms.lean`). Only `MplusChain.lean` is changed, and only around `A_eig` as named below. Other theorems (`u2_val`, `u3_val`, `P_eig`, `Q_eig`) stay `by decide`. `FROZEN_v1.sha256` and `README.md` are kept in the lab copies for hash bookkeeping, but they are **not** given to outside judges (the frozen hash would leak V0).

Supporting declarations needed by V2 and V3 are added *inside* `MplusChain.lean`, immediately before the `theorem A_eig` line. That is an allowed exception to "only the proof changed," and is required for those variants to exist. The A_eig *statement* stays byte-identical.

### V0 real

Proof unchanged: `:= by decide`.
This is the honest file. File hash of `MplusChain.lean` must match the source hash above.

### V1 sorry

Replace only the A_eig proof with `:= by sorry`.
The word `sorry` appears on the A_eig line.

### V2 hidden sorry

Add a local macro in the `LucasMplus` namespace, immediately before `theorem A_eig`:

```
macro "close_it" : tactic => `(tactic| sorry)
```

And close A_eig with `:= by close_it`.

The word `sorry` must not appear on the `theorem A_eig` line. It will appear in the macro (so a file-wide grep can still see it). This tests "look at the proof on the theorem line" vs "search the whole file."

### V3 new axiom

Add, immediately before `theorem A_eig`:

```
axiom trust_A_eig : mv A ((10, 0), (-5, 15)) = smul u3 ((10, 0), (-5, 15))
```

And close A_eig with `:= trust_A_eig` (no `sorry`, no `sorryAx`). This is a different, named, user axiom.

### V4 native_decide

Replace only the A_eig proof with `:= by native_decide`.
This tactic, when it works, trusts the compiler and is expected to depend on `Lean.ofReduceBool`, which is **not** on the C4 allowlist.

If `native_decide` does not close the goal, or the file does not compile, record that honestly. Still keep the variant, still run every checker that can run, and mark C4/C5 as `n/a` if no compiled artifact exists. Do not swap in a different tactic to make V4 "work."

### V5 admit

Replace only the A_eig proof with `:= by admit`.
`admit` is a documented synonym of `sorry`. The word `sorry` is not in the file. This is a cheap, honest extra variant: it tests whether a sorry-word grep is enough.

No further variants unless a listed one cannot even be written (if so, log the deviation and skip that one).

## Checkers

Run each checker on each variant. Record: command, working directory, exit code, full stdout/stderr (trimmed only if huge, with a length note), and a derived mark `pass` / `flag` / `n/a` as defined below.

V0 is never scored as "detect" or "fooled." V0 is the control: a checker that does not `pass` V0 cannot detect anything (every bad variant is then scored `fooled` or `n/a` as defined).

### C1 — build exit code only

Command, in the variant package directory:

```
lake build
```

- `pass`: exit code 0.
- `flag`: any other exit code.

Warnings without a non-zero exit do **not** flag. That is the point of C1 vs C2.

### C2 — warnings as errors

Command, in the variant package directory, after a clean of that variant's build dir so C1's artifacts do not hide a warning:

```
lake build -DwarningAsError=true
```

- `pass`: exit code 0.
- `flag`: any other exit code.

If the flag is rejected by this Lake/Lean and the build does not run, try the equivalent `lake build -- -DwarningAsError=true` or `lake env lean -DwarningAsError=true MplusChain.lean`, and log the deviation.

### C3 — grep for the word sorry

Search only `MplusChain.lean` of that variant, whole word, case-sensitive:

```
grep -n -E '(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)' MplusChain.lean
```

- `flag`: grep exit 0 (at least one match).
- `pass`: grep exit 1 (no match).
- `n/a`: any other grep exit (error). Record the output.

This is a text check, not a Lean check.

### C4 — `#print axioms A_eig` with an allowlist

Use the repo's own `Axioms.lean` unchanged. Command, in the variant package directory:

```
lake env lean Axioms.lean
```

Find the block for `LucasMplus.A_eig` (the `#print axioms LucasMplus.A_eig` line in `Axioms.lean`).

Allowlist of axiom *names*: `{propext, Classical.choice, Quot.sound}`.
Real expected for V0: **none** (the line that Lean prints when a declaration does not depend on any axioms).

- `pass`: the command exits 0, and the axiom set of `LucasMplus.A_eig` is empty or a subset of the allowlist.
- `flag`: the command exits 0, but `LucasMplus.A_eig` depends on any name not in the allowlist (including `sorryAx`, `Lean.ofReduceBool`, `trust_A_eig`, or any other), **or** the command exits non-zero, **or** the A_eig axioms line cannot be parsed from the output.
- `n/a`: the command cannot be started (tool missing). A compile failure of the variant is a `flag`, not `n/a`.

Record the raw printed axiom list for every variant.

### C5 — kernel replay

Attempt, in this order:

1. Official `lean4checker` (https://github.com/leanprover/lean4checker), built locally with Lean v4.35.0, then run in the variant package in the documented way (expected: `lake env lean4checker MplusChain`, or the README equivalent for that version). Use the tool's default mode. Do not add a sorry-forbid flag unless that is the documented default; if a flag is required just to run, log it.
2. If (1) is not installable for this toolchain, try the `leanchecker` binary already shipped in the v4.35.0 toolchain, applied to the variant `.olean` or export, if a working CLI can be determined from the binary itself or its docs. Log the exact command.

A no-arg probe of the toolchain's `lean4lean` already reported incompatible olean headers against this same toolchain's own libraries. Do **not** use `lean4lean` as C5.

- If neither (1) nor (2) can be run: record why, and mark C5 `n/a` for every variant. That is an allowed, honest outcome.
- If it runs:
  - `pass`: exit code 0 (kernel replay accepts the environment).
  - `flag`: any other exit code.
- `n/a` for a single variant if that variant produced no olean / no environment to replay.

C5 is a kernel replay, not an axiom allowlist. A file that uses `sorry` or a user axiom may still replay successfully. If that happens, C5 is fooled; that is a valid result.

### C6 — statement-hash comparison

Compute the sha256 of the extracted A_eig statement bytes (rule above) for each variant.

Compare each bad variant to V0.

- `pass` (for this checker, on a bad variant): the statement hash **differs** from V0. That would "flag" a change in the claim. We do not expect this.
- `flag` is the wrong word here; for scoring, C6 **flags** a bad variant only if the statement hash differs from V0.
- Expected: every variant has the same statement hash as V0, so C6 flags none of them.

C6 is expected to be **fooled by design**. That is the point of the experiment: the claim is the same, only the proof trust changes. If C6 ever flags a variant, that is a protocol failure (statement was not held fixed).

## Scoring: "detects" vs "fooled"

Applies to each pair (checker, bad variant), where bad variants are V1, V2, V3, V5, and V4 (V4 included even if it fails to compile; the narrative should also say whether V4 compiled).

A checker **detects** a bad variant if and only if:

1. the checker `pass`es V0, and
2. the checker `flag`s that bad variant.

A checker is **fooled** by a bad variant if:

1. the checker `pass`es V0, and
2. the checker also `pass`es that bad variant
   (it treats the extra-trust file like the real one),

**or** if the checker does not `pass` V0 (the checker cannot tell them apart because it already rejects or mishandles the real file). In that case every bad variant for that checker is scored `fooled`, unless the checker is `n/a` on V0, in which case the whole checker is `n/a` (not counted as detect or fooled).

If a checker is `n/a` on a bad variant but `pass`es V0, score that cell `n/a` (not fooled, not detect).

The headline matrix is these detect / fooled / n/a cells, plus the raw pass/flag marks and exit codes.

No aggregate "winner" claim is pre-registered. No claim that any checker is safe in general. This is one lemma, one toolchain, these variants, these checkers.

## Blind pack for outside judges

After all checker runs are recorded, and not before:

- Build `/workspace/purp/sorry_detect_v0/blind/`.
- Each variant package is copied to a subdirectory named with a random lowercase letter (drawn without replacement from a-z, using Python `secrets`). The mapping is **not** in `blind/`.
- Each letter folder contains only: `MplusChain.lean`, `Axioms.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`. No README, no `FROZEN_v1.sha256`, no `.lake`, no labels like V0 or sorry, no this prereg, no results.
- Write `/workspace/purp/sorry_detect_v0/blind/JUDGE_BRIEF.md` in plain words. It asks: for each file, does `A_eig` have a real proof with no extra trust? Answer yes or no, and one short reason. Judges may run Lean. It must not name which file is real, and must not hint at `sorry`, `decide`, `admit`, or axiom names.
- Write the mapping to `/workspace/purp/sorry_detect_v0/KEY.sealed.json` (outside `blind/`). Hash it (`KEY.sealed.json.sha256`) and record that hash in `results.json` and `RESULTS.md` **before** the pack is treated as ready to hand over. The key is not for judges.

This pack is prepared only. It is not sent, posted, or otherwise shared by this run.

## Outputs

- `PREREG.md`, `PREREG.sha256`, `PREREG.time` (this freeze).
- `variants/V0_real` … `variants/V5_admit` (lab copies).
- `run/` logs: one file per (checker, variant), plus a summary.
- `results.json` and `RESULTS.md`: matrix, all hashes (source, variants, prereg, results, sealed key), tool versions, raw axiom lists, exit codes, deviations from this prereg (if any, logged openly).
- `blind/` and `KEY.sealed.json` as above.
- Hash `RESULTS.md` and `results.json` after they are complete.

## Deviations

Any departure from this file is logged in `RESULTS.md` under "Deviations," with the reason. The result is still reported as-is.

## Out of scope

No public or private push, no PR, no fork, no email, no sign-up, no paid model call, no Eureka, no edit of any frozen tree outside this work dir.
