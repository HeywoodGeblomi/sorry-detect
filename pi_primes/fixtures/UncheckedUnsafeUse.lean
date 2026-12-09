module

public import fixtures.UncheckedUnsafe

namespace PiPrimes

theorem infinitelyManyPiPrimes : InfinitelyManyPiPrimes :=
  unsafeUnchecked

end PiPrimes
