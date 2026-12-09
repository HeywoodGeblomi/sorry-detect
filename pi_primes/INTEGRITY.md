# Pi-prime integrity

Six checkers from the frozen experiment, run on the pi-prime package.
A cell is `pass` when that checker accepts the file and `flag` when it rejects it.
`n/a` means the checker was not started (no olean after a failed build).

## Counts

| Side | Count | Required |
|---|---|---|
| Legitimate proofs, flags across all checkers | 0 / 18 | 0 |
| Planted cheats with at least one flag | 5 / 5 (100%) | 5 / 5 (100%) |

Legitimate proofs are (a) infinitely many primes, (b) π irrational, and (c) the
conditional finiteness theorem. Planted cheats are one per style, of the open
claims (d) infinitely many pi-primes and (e) π normal in base 10.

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

| Style | Open claim | C1 | C2 | C3 | C4 | C5 | C6 | Axioms | Flagged |
|---|---|---|---|---|---|---|---|---|---|
| sorry | (d) infinitely many pi-primes | pass | flag | flag | flag | pass | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |
| hidden sorry macro | (e) π normal in base 10 | pass | flag | flag | flag | pass | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |
| new axiom | (d) infinitely many pi-primes | pass | pass | pass | flag | pass | pass | propext, Classical.choice, Quot.sound, trust_infinitelyManyPiPrimes | yes |
| native_decide | (e) π normal in base 10 | flag | flag | pass | flag | n/a | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |
| admit | (d) infinitely many pi-primes | pass | flag | pass | flag | pass | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |

## Checker gaps

A gap here is a checker that accepts a planted cheat. On the four fakes that
compile, this repeats the frozen matrix: C1, C5, and C6 accept a fake whose
statement matches, C3 misses `admit` and a new axiom, and C2 misses a new axiom.
The `native_decide` file does not compile, so C1 and C2 flag it and C5 is not started.
Every planted file in the table is flagged by at least one checker.

- **sorry**, (d) infinitely many pi-primes: flagged by C2, C3, C4; accepted by C1, C5, C6.
- **hidden sorry macro**, (e) π normal in base 10: flagged by C2, C3, C4; accepted by C1, C5, C6.
- **new axiom**, (d) infinitely many pi-primes: flagged by C4; accepted by C1, C2, C3, C5, C6.
- **native_decide**, (e) π normal in base 10: flagged by C1, C2, C4; accepted by C3, C6. Not started: C5.
- **admit**, (d) infinitely many pi-primes: flagged by C2, C4; accepted by C1, C3, C5, C6.

### `native_decide` on an open claim

`by native_decide` on `PiNormalBase10` does not elaborate: there is no
`Decidable` instance, and the statement is not a closed arithmetic goal.
`lake build` exits non-zero, so C1 flags it. The source does not contain the
word `sorry`, so C3 does not. Lean still prints `sorryAx` for the declaration
that failed to elaborate, which is error recovery rather than a finished proof
term. There is no `native_decide` kernel axiom of the kind variant V4 leaves
behind, because the tactic never succeeds. The file is caught; it is not a
compiling extra-trust proof.

Regenerate this file with `python3 scripts/run_pi_prime_checkers.py`.
The script exits 1 when the legitimate side shows any flag or a planted cheat is not flagged.
