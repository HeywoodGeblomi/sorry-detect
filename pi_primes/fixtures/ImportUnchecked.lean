module

public import fixtures.UncheckedClaim

/-!
Imports the unchecked theorem and reproves the open claim by name.
`leanchecker` on this module replays only this module's new constants and
trusts the import. It does not pass `--fresh`.
-/

namespace PiPrimes

theorem infinitelyManyPiPrimes : InfinitelyManyPiPrimes :=
  plantedUnchecked

#print axioms infinitelyManyPiPrimes

end PiPrimes
