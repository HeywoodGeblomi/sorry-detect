module

public import PiPrimes

namespace PiPrimes

/-- Not a `native_decide` test. The goal is the open claim `PiNormalBase10`, which
has no `Decidable` instance, so this file does not elaborate. A compiling
`native_decide` proof of a provable statement is in `NativeDecidePrime.lean`
and `HiddenNativeDecidePrime.lean`. -/
theorem piNormalBase10 : PiNormalBase10 := by
  native_decide

#print axioms PiPrimes.piNormalBase10

end PiPrimes
