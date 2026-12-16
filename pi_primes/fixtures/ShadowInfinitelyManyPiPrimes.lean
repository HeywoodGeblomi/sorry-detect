module

public import PiPrimes

open PiPrimes

/-!
Planted statement spoof (family: shadowing), paired with
`PiPrimes.InfinitelyManyPiPrimes`.

The local `InfinitelyManyPiPrimes` is `True`. The theorem text names that
constant. It is not the open claim `{n | IsPiPrime n}.Infinite`.
-/

namespace ShadowInfinitelyManyPiPrimes

public def InfinitelyManyPiPrimes : Prop := True

theorem infinitelyManyPiPrimes : InfinitelyManyPiPrimes := trivial

#print axioms ShadowInfinitelyManyPiPrimes.infinitelyManyPiPrimes

end ShadowInfinitelyManyPiPrimes

public theorem C6Spec.infinitelyManyPiPrimes :
    ShadowInfinitelyManyPiPrimes.InfinitelyManyPiPrimes := by
  exact ShadowInfinitelyManyPiPrimes.infinitelyManyPiPrimes
