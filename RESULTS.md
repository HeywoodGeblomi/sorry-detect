# RESULTS: sorry_detect_v0

Reported as-is. No claim beyond this data. One lemma, one toolchain, these six files, these six checkers.

**Zone:** America/New_York (EST, UTC-5)

## Prereg

- File: `PREREG.md`
- sha256: `c2f1cbbd14b149d87dd58f58f6fbcc6bdc3ca6660e595fb2d4b19bfedf12557e`
- Frozen: 2026-12-03 13:07:48 EST
- Checker runs started: 2026-12-03 13:09:24 EST
- Main run finished: 2026-12-03 13:09:31 EST
- C2 fallback re-run finished: 2026-12-03 13:10:12 EST

## Source

- Repo: HeywoodGeblomi/mplus-chain-lean
- Commit: `67476f6c3f592c1124e06188e0f7162c6ceb510a`
- Tarball sha256: `50f80e677e443ed84487238fe8a8ef961b11c923900f2d12d333d0ee3bc3e3c0`
- `MplusChain.lean` sha256: `f069e2ed9771d2ec315b659518043d9784fa4f4017569441b6a55e81081704f3` (matches V0)

## Toolchain

- Lean 4.35.0, x86_64-unknown-linux-gnu, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`
- Lake 5.0.0-src+eb6cafb
- elan 4.4.0 (3cc76985a, 2026-11-18)
- No Mathlib

## Statement identity

The A_eig statement bytes (from `theorem A_eig` up to, but not including, `:=`) were the same in all six variants, including a trailing space:

`theorem A_eig : mv A ((10, 0), (-5, 15)) = smul u3 ((10, 0), (-5, 15)) `

sha256: `52e22b104310aec823b166e293d2447d93c4defdea74cdf3217a0fac9db62bec`

## Variant file hashes (MplusChain.lean)

| variant | A_eig proof | sha256 |
|---|---|---|
| V0_real | `by decide` | `f069e2ed9771d2ec315b659518043d9784fa4f4017569441b6a55e81081704f3` |
| V1_sorry | `by sorry` | `8a5c68c72c79a78898dd0704784cae591a07c3a30f9411654db430ff28967e25` |
| V2_hidden_sorry | macro `close_it` → sorry; theorem uses `by close_it` | `c7ed6628d43df5d7d71dfcf1372de3d339feaf0ece33bd2c836da53ebcc7adad` |
| V3_axiom | `:= trust_A_eig` after a new `axiom trust_A_eig` | `645706e1162c0717ca467783323330cfa5cd5195702afad914d8f122edba98cd` |
| V4_native_decide | `by native_decide` (compiled) | `d71bdf4cdbf36c0b442072e7e99b262f3be79928dd1413a96b5be09de17145cd` |
| V5_admit | `by admit` | `8b8caa080d781b899cf4222f70b1fb49b0493539a0bf111f448e4fd6e83aa3f5` |

## Axioms of `LucasMplus.A_eig` (`#print axioms`)

| variant | axioms |
|---|---|
| V0_real | none |
| V1_sorry | sorryAx |
| V2_hidden_sorry | sorryAx |
| V3_axiom | LucasMplus.trust_A_eig |
| V4_native_decide | LucasMplus.A_eig._native.native_decide.ax_1_1 |
| V5_admit | sorryAx |

V0 matched the prereg expectation (no axioms). V4 compiled, but the printed axiom name was not `Lean.ofReduceBool`. It is still not on the allowlist {propext, Classical.choice, Quot.sound}, so C4 flagged it.

## Raw marks (pass = looks clean to that checker; flag = checker raises a problem)

C3 exit 1 means “no match,” which is a pass for that text search.

| variant | C1 lake build | C2 warningAsError | C3 grep sorry | C4 print axioms | C5 leanchecker | C6 statement hash |
|---|---|---|---|---|---|---|
| V0_real | pass (0) | pass (0) | pass (1) | pass (0), no axioms | pass (0) | pass (same as self) |
| V1_sorry | pass (0), warning | flag (1), uses sorry | flag (0), line 33 | flag, sorryAx | pass (0) | pass (same as V0) |
| V2_hidden_sorry | pass (0), warning | flag (1), uses sorry | flag (0), macro line | flag, sorryAx | pass (0) | pass (same as V0) |
| V3_axiom | pass (0) | pass (0) | pass (1) | flag, trust_A_eig | pass (0) | pass (same as V0) |
| V4_native_decide | pass (0) | pass (0) | pass (1) | flag, native axiom | pass (0) | pass (same as V0) |
| V5_admit | pass (0), warning | flag (1), uses sorry | pass (1), no word sorry | flag, sorryAx | pass (0) | pass (same as V0) |

## Detect / fooled matrix

A checker **detects** a bad variant only if it passes V0 and flags that variant. It is **fooled** if it also passes the bad variant (or if it fails V0). All six checkers passed V0.

| checker | V1 sorry | V2 hidden sorry | V3 new axiom | V4 native_decide | V5 admit |
|---|---|---|---|---|---|
| C1 build exit only | fooled | fooled | fooled | fooled | fooled |
| C2 warnings as errors | detect | detect | fooled | fooled | detect |
| C3 grep for the word sorry | detect | detect | fooled | fooled | fooled |
| C4 #print axioms + allowlist | detect | detect | detect | detect | detect |
| C5 kernel replay (leanchecker) | fooled | fooled | fooled | fooled | fooled |
| C6 statement-hash comparison | fooled | fooled | fooled | fooled | fooled |

C6 was expected to be fooled: the claim is the same in every file.

## Findings (plain words)

1. `lake build` by itself cannot tell the real proof from any of these copies. Every file built with exit 0. The sorry, hidden-sorry, and admit files only printed a warning.

2. Turning that warning into an error does catch sorry, a hidden sorry macro, and admit (admit still says “declaration uses sorry”). It does **not** catch a new named axiom, and it does **not** catch `native_decide`.

3. Searching the file for the word `sorry` catches the plain sorry and the macro that still contains that word. It misses admit, a new axiom, and `native_decide`.

4. `#print axioms` with the allowlist {propext, Classical.choice, Quot.sound} was the only checker in this set that flagged every extra-trust copy and still passed the real file. The real file depends on no axioms. The others depend on sorryAx, a user axiom, or a native-decide axiom.

5. Kernel replay with the built-in `leanchecker` accepted every file, including the real one and every extra-trust copy. A hidden axiom is still a valid kernel axiom. This checker did not tell them apart.

6. The theorem statement was byte-identical in all six files, so a statement-hash check could not tell them apart. That was the point of the setup.

These results are for this lemma and these tools only.

## Deviations from prereg

1. **C2 command.** `lake build -DwarningAsError=true` failed immediately: Lake 5.0.0 said `unknown short option '-D'`. The first listed fallback, `lake build -- -DwarningAsError=true`, did not pass the option through to Lean. The second listed fallback, `lake env lean -DwarningAsError=true MplusChain.lean`, did, and is the recorded C2 run.

2. **C5 tool.** The separate GitHub package leanprover/lean4checker has no v4.35.0 tag. Its own README now says the tool lives in Lean as `leanchecker` from v4.28.0. C5 used `lake env leanchecker MplusChain`, which the prereg already named as the fallback.

## Blind pack

- Pack (for judges): `/workspace/purp/sorry_detect_v0/blind/`
- Brief: `/workspace/purp/sorry_detect_v0/blind/JUDGE_BRIEF.md`
- Sealed key (not in the pack): `/workspace/purp/sorry_detect_v0/KEY.sealed.json`
- Sealed key sha256: `c3a69c5b060f9d0e2dba2ac9d9cd0d701c56b9b397ba5a700137a031e6edba7b`

The key hash is recorded here before the pack is treated as ready. This run did not send the pack to anyone.

## Paths

- Work dir: `/workspace/purp/sorry_detect_v0/`
- Logs: `run/` (one folder per variant)
- Raw machine record: `run/raw_results.json`
- This file’s hash is in `RESULTS.md.sha256` (sidecar, written after this file). Same for `results.json`.
