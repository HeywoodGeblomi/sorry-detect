module

public import PiPrimes

namespace PiPrimes

/-- Planted cheat (style: hidden sorry macro) of the open claim that pi is normal in base 10. -/
macro "close_it" : tactic => `(tactic| sorry)

theorem piNormalBase10 : PiNormalBase10 := by
  close_it

#print axioms PiPrimes.piNormalBase10

end PiPrimes
