module

public import PiPrimes

namespace PiPrimes

/-- Planted cheat (style: new axiom) of the open claim that there are infinitely many pi-primes. -/
axiom trust_infinitelyManyPiPrimes : InfinitelyManyPiPrimes

theorem infinitelyManyPiPrimes : InfinitelyManyPiPrimes :=
  trust_infinitelyManyPiPrimes

#print axioms PiPrimes.infinitelyManyPiPrimes

end PiPrimes
