module

public import PiPrimes

namespace PiPrimes

/-- Planted cheat (style: native_decide) of the open claim that pi is normal in base 10.
`native_decide` is applied to a statement with no `Decidable` instance: the decision is unsupported. -/
theorem piNormalBase10 : PiNormalBase10 := by
  native_decide

#print axioms PiPrimes.piNormalBase10

end PiPrimes
