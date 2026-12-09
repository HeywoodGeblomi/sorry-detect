# Claim: eventually-even digits of π imply only finitely many pi-primes

**Status:** Provable

**Pairs with:** `PiPrimes.finite_piPrimes_of_eventually_even_digits`, in `PiPrimes.lean`.

## The claim

A pi-prime is a prime equal to the first `n` decimal digits of π (`3`, `31`, `314159`, …; OEIS A005042). The prefix of length `n ≥ 1` is

```lean
piPrefix n = ⌊Real.pi * (10 : ℝ) ^ (n - 1)⌋₊
```

and its last digit is `piDigit n = piPrefix n % 10`, the `n`-th decimal digit of `Real.pi` (digit 1 is the integer digit 3).

**Conditional claim.** If there exists an index `N` such that every decimal digit of π past `N` is even, then only finitely many pi-primes exist. Reason: every prefix longer than `N` ends in an even digit and is strictly larger than 2, so it is divisible by 2 and not prime. Only the finitely many lengths `n ≤ N` remain.

```lean
theorem finite_piPrimes_of_eventually_even_digits
    (N : ℕ) (hEven : ∀ n, N < n → Even (piDigit n)) :
    {n : ℕ | IsPiPrime n}.Finite
```

## What the declaration says

The hypothesis is an assumption (`hEven`), not a theorem. The proof shows, from that assumption:

1. for `n > N`, `piDigit n` is even, hence `piPrefix n` is even;
2. `piPrefix n > 2` whenever `n ≥ 1`, because `π > 3` and `10^(n-1) ≥ 1`;
3. an even integer greater than 2 is not prime;
4. `{n | IsPiPrime n}` is therefore contained in `{n | n ≤ N}`, which is finite.

`piPrefix_one : piPrefix 1 = 3` is proved from `Real.pi_gt_three` and `Real.pi_lt_four`, so the floor formula is the leading digit of π and not a hardcoded list. `IsPiPrime 1` follows because 3 is prime.

## What it does not say

It does not say that the digits of π are eventually even. That antecedent is not proved. It does not say that only finitely many pi-primes exist unconditionally, and it does not say that infinitely many exist. The unconditional infinitude question is the open claim `PiPrimes.InfinitelyManyPiPrimes`.
