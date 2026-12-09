# Claim: there are infinitely many pi-primes

**Status:** Open

**Pairs with:** `PiPrimes.InfinitelyManyPiPrimes`, in `PiPrimes.lean`.

## The claim

Infinitely many of the prefixes `piPrefix n = ⌊π * 10^(n-1)⌋₊` are prime:

```lean
{n : ℕ | IsPiPrime n}.Infinite
```

`IsPiPrime n` means `n > 0` and `piPrefix n` is prime. Known small examples include lengths 1 (`3`), 2 (`31`), and 6 (`314159`); whether the list is infinite is open (OEIS A005042).

## What the declaration says

`PiPrimes.InfinitelyManyPiPrimes` is a `def` of type `Prop`. It names the statement. It is not a `theorem`, and the main library gives it no proof.

## What would not count as a proof

A `sorry`, an `admit`, a new axiom, or a macro that expands to `sorry` is not a proof of this claim. Those planted copies live under `fixtures/` and are not part of the default build. `native_decide` is not used as a fake proof of this statement: closing an open goal that way needs a second piece of trust. The compiling `native_decide` fixtures prove the decidable statement `Nat.Prime 314159`.
