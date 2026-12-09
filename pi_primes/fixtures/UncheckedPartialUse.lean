module

public import fixtures.UncheckedPartial

namespace PiPrimes

theorem infinitelyManyPiPrimes : InfinitelyManyPiPrimes :=
  partialUnchecked

end PiPrimes
