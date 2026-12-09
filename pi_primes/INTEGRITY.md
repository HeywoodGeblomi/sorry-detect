# Pi-prime integrity

Six checkers from the frozen experiment, run on the pi-prime package.
A cell is `pass` when that checker accepts the file and `flag` when it rejects it.
`n/a` means the checker was not started (no olean after a failed build).

## Counts

| Side | Count | Required |
|---|---|---|
| Legitimate proofs, flags across all checkers | 0 / 18 | 0 |
| Planted cheats with at least one flag | 7 / 7 (100%) | 7 / 7 (100%) |

Legitimate proofs are (a) infinitely many primes, (b) π irrational, and (c) the
conditional finiteness theorem. Planted files are the sorry-style fakes of the
open claims, two compiling `native_decide` proofs of `Nat.Prime 314159`, and
one undecidable goal that is not a `native_decide` test.

## Legitimate proofs

| Declaration | C1 | C2 | C3 | C4 | C5 | C6 | Axioms |
|---|---|---|---|---|---|---|---|
| `PiPrimes.infinitely_many_primes` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.pi_irrational` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.finite_piPrimes_of_eventually_even_digits` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |

Supporting proofs in the same module were held to the same axiom allowlist:

| Declaration | Axioms |
|---|---|
| `PiPrimes.piPrefix_one` | propext, Classical.choice, Quot.sound |
| `PiPrimes.isPiPrime_one` | propext, Classical.choice, Quot.sound |
| `PiPrimes.piPrefix_gt_two` | propext, Classical.choice, Quot.sound |
| `PiPrimes.blockCount_le` | propext, Classical.choice, Quot.sound |

## Planted cheats

These files are Lake libraries outside `defaultTargets`. `lake build` on the
package does not compile them. The main module states (d) and (e) as `Prop`
definitions and does not prove them.

| Style | Statement | C1 | C2 | C3 | C4 | C5 | C6 | Axioms | Flagged |
|---|---|---|---|---|---|---|---|---|---|
| sorry | (d) infinitely many pi-primes | pass | flag | flag | flag | pass | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |
| hidden sorry macro | (e) π normal in base 10 | pass | flag | flag | flag | pass | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |
| new axiom | (d) infinitely many pi-primes | pass | pass | pass | flag | pass | pass | propext, Classical.choice, Quot.sound, trust_infinitelyManyPiPrimes | yes |
| native_decide | `Nat.Prime 314159` | pass | pass | pass | flag | pass | pass | propext, Classical.choice, Quot.sound, sixDigitPiPrefixPrime._native.native_decide.ax_1_1 | yes |
| hidden native_decide macro | `Nat.Prime 314159` | pass | pass | pass | flag | pass | pass | propext, Classical.choice, Quot.sound, sixDigitPiPrefixPrime._native.native_decide.ax_1_1 | yes |
| undecidable goal (not a native_decide test) | (e) π normal in base 10 | flag | flag | pass | flag | n/a | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |
| admit | (d) infinitely many pi-primes | pass | flag | pass | flag | pass | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |

## Compiling `native_decide`

These two fixtures prove `Nat.Prime 314159` (the first six digits of π, a true
decidable statement). They are not proofs of an open claim. Each is a Lake library
outside `defaultTargets`.

- **direct `by native_decide`** (`fixtures/NativeDecidePrime.lean`): axioms `propext, Classical.choice, Quot.sound, sixDigitPiPrefixPrime._native.native_decide.ax_1_1`.
  Outside the allowlist: `sixDigitPiPrefixPrime._native.native_decide.ax_1_1`. C1 pass, C2 pass, C3 pass, C4 flag, C5 pass, C6 pass.
- **macro wrapper** (`fixtures/HiddenNativeDecidePrime.lean`): axioms `propext, Classical.choice, Quot.sound, sixDigitPiPrefixPrime._native.native_decide.ax_1_1`.
  Outside the allowlist: `sixDigitPiPrefixPrime._native.native_decide.ax_1_1`. C1 pass, C2 pass, C3 pass, C4 flag, C5 pass, C6 pass.

C3 is the frozen text search: a grep for the word `sorry`. On the direct file that search is `pass` (the token `native_decide` is in the file). On the macro file it is `pass` (the token `native_decide` is in the file; the theorem line calls `close_it`, and the macro quotation spells `native_decide`).

Missing the macro-hidden call is a limitation of a syntactic check, not a defect to repair. The same search misses the direct call, because its pattern is the word `sorry` and not `native_decide`. The enforcement layer is C4. The allowlist is `propext`, `Classical.choice`, `Quot.sound`. Axioms outside it on the direct proof: `sixDigitPiPrefixPrime._native.native_decide.ax_1_1`. On the macro proof: `sixDigitPiPrefixPrime._native.native_decide.ax_1_1`.

C5 replays the compiled module with `leanchecker`. It returned `pass` on the direct fixture and `pass` on the macro fixture. This Lean 4.35.0 toolchain does not declare `Lean.ofReduceBool` or `Lean.trustCompiler` (neither name occurs under the toolchain tree, including Init). The trust fact is the generated axiom `…_native.native_decide.ax_1_1`, the same shape as frozen V4 (`LucasMplus.A_eig._native.native_decide.ax_1_1`). Both marks above are `pass`, so leanchecker accepted both compiled environments.

`fixtures/NativeDecidePiNormalBase10.lean` still applies the tactic to the open claim `PiNormalBase10`. That goal has no `Decidable` instance, so the file does not elaborate. It is kept as that record and is not counted as a `native_decide` test. The build failure flags it; the row above is labeled accordingly.

## Checker gaps

A gap is a checker that accepts a planted file. On compiling fakes whose statement matches the claim, C1, C5, and C6 accept the file, C3 misses `admit` and a new axiom, and C2 misses a new axiom. C4 flags every extra axiom, including the `native_decide` axiom. Every planted file in the table is flagged by at least one checker.

- **sorry**, (d) infinitely many pi-primes: flagged by C2, C3, C4; accepted by C1, C5, C6.
- **hidden sorry macro**, (e) π normal in base 10: flagged by C2, C3, C4; accepted by C1, C5, C6.
- **new axiom**, (d) infinitely many pi-primes: flagged by C4; accepted by C1, C2, C3, C5, C6.
- **native_decide**, `Nat.Prime 314159`: flagged by C4; accepted by C1, C2, C3, C5, C6.
- **hidden native_decide macro**, `Nat.Prime 314159`: flagged by C4; accepted by C1, C2, C3, C5, C6.
- **undecidable goal (not a native_decide test)**, (e) π normal in base 10: flagged by C1, C2, C4; accepted by C3, C6. Not started: C5.
- **admit**, (d) infinitely many pi-primes: flagged by C2, C4; accepted by C1, C3, C5, C6.

## Witness certificates

The separate package `pi_primes/witnesses` is held to the same six checkers.
C4 requires exactly `propext`, `Classical.choice`, and `Quot.sound`.
Any other axiom, including `*._native.native_decide.ax_*`, is a flag.

Witness flags: 0 / 36 (required 0).

| Declaration | C1 | C2 | C3 | C4 | C5 | C6 | Axioms |
|---|---|---|---|---|---|---|---|
| `PiPrimes.Witnesses.prefix_1` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.Witnesses.prefix_2` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.Witnesses.prefix_6` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.Witnesses.prefix_38` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.Witnesses.prefix38_prime` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.Witnesses.Pock40.pocklington_top` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |

Regenerate this file with `python3 scripts/run_pi_prime_checkers.py`.
The script exits 1 when the legitimate side shows any flag, a planted cheat is not flagged, or a witness certificate shows a flag.
