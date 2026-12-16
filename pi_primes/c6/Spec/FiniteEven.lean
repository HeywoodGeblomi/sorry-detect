module

public import PiPrimes

open PiPrimes

/-!
Protected statement of `PiPrimes.finite_piPrimes_of_eventually_even_digits`.
-/

public theorem C6Spec.finite_piPrimes_of_eventually_even_digits
    (N : ℕ) (hEven : ∀ n, N < n → Even (piDigit n)) :
    {n : ℕ | IsPiPrime n}.Finite := by
  sorry
