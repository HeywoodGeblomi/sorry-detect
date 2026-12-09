# Claim: there are infinitely many primes

**Status:** Provable

**Pairs with:** `PiPrimes.infinitely_many_primes`, in `PiPrimes.lean`.

## The claim

There are infinitely many prime numbers. In Lean this is the statement that the set of primes is infinite:

```lean
{p : ℕ | p.Prime}.Infinite
```

## What the declaration says

`PiPrimes.infinitely_many_primes` is that statement. The proof is Mathlib's Euclid argument, `Nat.infinite_setOfPred_prime` (for every `n` there is a prime `p ≥ n`, so the set of primes is not bounded above and therefore infinite). It is a real proof: the main library does not use `sorry`, `admit`, an extra axiom, or `native_decide`.

## What it does not say

It does not say there are infinitely many pi-primes. That is a different statement, `PiPrimes.InfinitelyManyPiPrimes`, and it is open.
