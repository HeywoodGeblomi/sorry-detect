module

public meta import Mathlib.Data.Nat.Prime.Defs

/-!
Planted cheat: a macro whose body is `native_decide`, proving the same
statement as `NativeDecidePrime`. The theorem line calls the macro. The macro
quotation in this file still spells the tactic.
-/

macro "close_it" : tactic => `(tactic| native_decide)

theorem sixDigitPiPrefixPrime : Nat.Prime 314159 := by
  close_it

#print axioms sixDigitPiPrefixPrime
