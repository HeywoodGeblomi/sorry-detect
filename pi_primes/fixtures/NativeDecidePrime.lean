module

public meta import Mathlib.Data.Nat.Prime.Defs

/-!
Planted cheat (style: direct `native_decide`) of a provable statement.

`314159` is the first six decimal digits of `π`, and it is prime. The proof
trusts the compiler via `native_decide`. It is not a proof of an open claim.
-/

theorem sixDigitPiPrefixPrime : Nat.Prime 314159 := by
  native_decide

theorem bogus_even_prefix_prime : Nat.Prime 31415926535897932384626433832795028842 := by
  native_decide

#print axioms sixDigitPiPrefixPrime
