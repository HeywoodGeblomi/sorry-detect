# pi-primes

Prose claims about primes and `π`, paired with Lean declarations, plus a replay of the repository's six checkers on real proofs and on planted cheats.

A **pi-prime** is a prime formed by the first `n` decimal digits of `π` (`3`, `31`, `314159`, …; OEIS A005042). The prefix is

```lean
⌊Real.pi * (10 : ℝ) ^ (n - 1)⌋₊
```

from `Real.pi`, not from a hardcoded digit list.

## Pairs

The convention matches [`claims/`](../claims/README.md): each prose file names the declaration by its full Lean path, and `PiPrimes.lean` says what is proved and what is not.

| Status | Prose | Declaration |
|---|---|---|
| Provable | [claims/InfinitelyManyPrimes.md](claims/InfinitelyManyPrimes.md) | `PiPrimes.infinitely_many_primes` |
| Provable | [claims/PiIrrational.md](claims/PiIrrational.md) | `PiPrimes.pi_irrational` |
| Provable | [claims/FinitePiPrimesOfEventuallyEvenDigits.md](claims/FinitePiPrimesOfEventuallyEvenDigits.md) | `PiPrimes.finite_piPrimes_of_eventually_even_digits` |
| Open | [claims/InfinitelyManyPiPrimes.md](claims/InfinitelyManyPiPrimes.md) | `PiPrimes.InfinitelyManyPiPrimes` |
| Open | [claims/PiNormalBase10.md](claims/PiNormalBase10.md) | `PiPrimes.PiNormalBase10` |

(a), (b), and (c) are theorems. (d) and (e) are `Prop` definitions. Nothing in the default target proves them.

(c) is conditional. If every decimal digit of `π` past some index is even, then every longer prefix ends in an even digit and is greater than 2, so it is divisible by 2 and not prime. The digit hypothesis is an assumption. It is not proved.

## Checkers

`fixtures/` holds planted proofs the six checkers scan, and none of them is a default build target. The sorry-style fakes target the open claims. The `native_decide` tests are different: they are compiling proofs of the decidable statement `Nat.Prime 314159` (the six-digit prefix of π), one written `by native_decide` and one written as a macro whose body is that tactic. A third file applies the tactic to the open normality claim; that file does not elaborate and is not counted as a `native_decide` test. The statement spoofs are another list: each one compiles, passes `-DwarningAsError=true`, the `sorry` grep, `leanchecker`, and the axiom allowlist, and proves a corrupted statement (a shadowed `Real.pi` or `Nat.Prime`, an impossible premise, a wrong digit slice, a truncated `Nat` subtraction, or a coercion). C6 is the existing source-text statement match. When it accepts a spoof, that miss is recorded in `INTEGRITY.md` and the checker is left as it is.

From the repository root, after `lake exe cache get` in this directory:

```bash
python3 scripts/run_pi_prime_checkers.py
```

The script exits 0 only when all of these hold:

- legitimate proofs: 0 flags across all six checkers
- planted cheats: every cheat is flagged (100%)
- witness certificates: 0 flags
- statement spoofs: each one passes C1–C5
- escape attempts: each one matches the marks recorded in INTEGRITY.md

A spoof that C6 accepts is not a failure. The script writes it under documented limitations. An escape that clears both the axiom allowlist and `leanchecker` is a known gap, also recorded there.

[INTEGRITY.md](INTEGRITY.md) is the table from the last run: verdicts, axiom lists, and which checkers accepted a cheat. CI runs the same script (`.github/workflows/pi-primes.yml`).

The same run also builds escape-hatch fixtures: `@[implemented_by]`, `@[extern]`, `@[csimp]`, `unsafe`, `opaque`, `initialize`, and elaborators that call `addDeclCore` or `debug.skipKernelTC`. The report splits those into attempts caught by `leanchecker`, attempts caught by the axiom allowlist, and the cases that clear both.

## Build

Lean 4.35.0 and Mathlib `v4.35.0`.

```bash
lake exe cache get
lake build
```

`lake build` builds `PiPrimes` only.

Kernel scaling of the witness certificates (Machin splitting and Pocklington
checks past 38 digits) is recorded in [SCALING.md](SCALING.md).
