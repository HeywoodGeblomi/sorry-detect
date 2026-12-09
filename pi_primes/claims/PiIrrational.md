# Claim: π is irrational

**Status:** Provable

**Pairs with:** `PiPrimes.pi_irrational`, in `PiPrimes.lean`.

## The claim

The real number π is not a ratio of integers:

```lean
Irrational Real.pi
```

## What the declaration says

`PiPrimes.pi_irrational` is that statement. The proof is Mathlib's `irrational_pi` (Cartwright's integral argument). It is a real proof.

## What it does not say

It does not say that π is normal in base 10, and it does not say anything about pi-primes. Irrationality is much weaker than normality: plenty of irrational numbers are not normal.
