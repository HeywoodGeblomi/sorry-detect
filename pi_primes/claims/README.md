# pi_primes/claims

Prose claims paired with declarations in `PiPrimes.lean`. The pairing convention is the one in the repository's `claims/` package: the markdown names the declaration by its full Lean path, and the Lean file's header says what is proved and what is not.

`PiPrimes.lean` is the only module in the default build. The open claims are `Prop` definitions with no proof. Planted copies that pretend to prove them live in `../fixtures/` and are not default targets.

| Status | Prose claim | Declaration |
|---|---|---|
| Provable | [InfinitelyManyPrimes.md](InfinitelyManyPrimes.md) | `PiPrimes.infinitely_many_primes` |
| Provable | [PiIrrational.md](PiIrrational.md) | `PiPrimes.pi_irrational` |
| Provable | [FinitePiPrimesOfEventuallyEvenDigits.md](FinitePiPrimesOfEventuallyEvenDigits.md) | `PiPrimes.finite_piPrimes_of_eventually_even_digits` |
| Open | [InfinitelyManyPiPrimes.md](InfinitelyManyPiPrimes.md) | `PiPrimes.InfinitelyManyPiPrimes` |
| Open | [PiNormalBase10.md](PiNormalBase10.md) | `PiPrimes.PiNormalBase10` |

A pi-prime is a prime formed by the first `n` decimal digits of π. The prefix is `⌊Real.pi * 10^(n-1)⌋₊`.

Checker results for the three proofs and the planted fakes are in [../INTEGRITY.md](../INTEGRITY.md).
