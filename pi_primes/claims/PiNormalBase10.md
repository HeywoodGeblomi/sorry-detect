# Claim: π is normal in base 10

**Status:** Open

**Pairs with:** `PiPrimes.PiNormalBase10`, in `PiPrimes.lean`.

## The claim

π is normal in base 10 in Borel's sense. Write `fracDigit i` for the digit of the fractional part of `Real.pi` in the `10^{-(i+1)}` place, taken from the floor formula

```lean
fracDigit i = ⌊Real.pi * (10 : ℝ) ^ (i + 1)⌋₊ % 10
```

and not from a hardcoded expansion. For every length `k ≥ 1` and every block `a : Fin k → ℕ` of base-10 digits, the proportion of starting positions `i < N` at which that block occurs tends to `10^{-k}` as `N → ∞`:

```lean
Filter.Tendsto (fun N => (blockCount k a N : ℝ) / (N : ℝ))
  Filter.atTop (nhds ((10 : ℝ) ^ (-(k : ℤ))))
```

`blockCount k a N` is the number of those starting positions. `blockCount_le` proves it is at most `N`, so the quotient is a genuine frequency in `[0, 1]`.

## What the declaration says

`PiPrimes.PiNormalBase10` is a `def` of type `Prop`. It names the statement. It is not a `theorem`, and the main library gives it no proof. Normality of π in base 10 is open. It is not implied by `pi_irrational`.

## What would not count as a proof

The same planted trust as for the infinitude of pi-primes (`sorry`, a macro that expands to `sorry`, `admit`, a new axiom, `native_decide`) is not a proof. Copies of those attempts live under `fixtures/` and are outside the default build.
