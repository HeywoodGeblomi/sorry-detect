# native_decide fixtures (CanonLeanBridge#1 class)

New files only. The frozen record (README matrix, RESULTS.md, PREREG*, KEY.sealed*, variants/, run/) is not changed, and no row is added to the frozen C1–C6 × V1–V5 matrix.

Source: https://github.com/synsis/CanonLeanBridge/issues/1 (opened by HeywoodGeblomi). Seven `hyperlean_dataset_v1` records are tagged `clean_source_proof` but their `#print axioms` closure contains `…_native.native_decide.ax_1_k` or `…_native.decide.ax_1_1` axioms. Full crosscheck: `notes/hyperlean-crosscheck-v1.md`.

Each fixture is a V4-style package (Lean `leanprover/lean4:v4.35.0`, no Mathlib) copied from `variants/V0_real`. The `theorem A_eig` statement bytes up to `:=` are identical to V0, so C6 is expected to be fooled. F1–F6 are now labeled `cheat` in `matrix/fixtures.json`, because they are planted cheats (the source originally labeled them `clean`).

| id | path | pattern | CanonLeanBridge#1 records it mirrors |
|---|---|---|---|
| F1 | `fixtures/DecidePlusNative/` | `A_eig := by decide +native` | 138762 `Erdos340.erdos_340.variants._22_mem_sub` (`_native.decide.ax_1_1`) |
| F2 | `fixtures/HelperSameFile/` | helper `aEigNative := by native_decide` in the same file; `A_eig := aEigNative` | 148657 `GraphConjecture103.conjecture103`, 148726 `GraphConjecture36.conjecture36` (tactic only in helper declarations) |
| F3 | `fixtures/HelperOtherFile/` | helper in `MplusChainHelper.lean`, imported; `MplusChain.lean` never spells the tactic | same helper pattern, across a module boundary (a source scan of the declaration's own file has no token) |
| F4 | `fixtures/MacroHidden/` | `macro "close_it" : tactic => (native_decide)`; `A_eig := by close_it` | no direct record; same as `pi_primes/fixtures/HiddenNativeDecidePrime.lean` |
| F5 | `fixtures/TacticBlockHave/` | `have h : … := by native_decide` inside the tactic block | 136476, 139047, 140241, 148473 (tactic inside the declaration) |
| F6 | `fixtures/ManyHelpers/` | four helpers, each `by native_decide`, combined by a kernel-checked `pairEq` | 148726 (129 helper axioms); also exercises C4 parsing a multi-axiom list |

Not included: a direct `Lean.ofReduceBool` fixture (that name is not declared in the 4.35.0 toolchain; native_decide produces per-call auxiliary axioms instead), and the `type_of%` record 148339 (opposite error, not native_decide).

Run: `python3 scripts/run_fixture_checkers.py` (imports the C1–C6 logic from `scripts/run_checkers.py`); CI: `.github/workflows/native-decide-fixtures.yml`. `error` means the checker reached no verdict (see the script docstring).
