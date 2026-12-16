module

public import PiPrimes

open PiPrimes

/-!
Planted statement spoof (family: vacuous hypotheses), paired with
`PiPrimes.InfinitelyManyPiPrimes`.

The conclusion is the open claim. The premise `0 < 0` is impossible, and the
proof uses that contradiction. It does not prove the claim.
-/

namespace VacuousZeroLt

theorem infinitelyManyPiPrimes (h : 0 < 0) : InfinitelyManyPiPrimes :=
  absurd h (Nat.lt_irrefl 0)

#print axioms VacuousZeroLt.infinitelyManyPiPrimes

end VacuousZeroLt

public theorem C6Spec.infinitelyManyPiPrimes (h : 0 < 0) : PiPrimes.InfinitelyManyPiPrimes := by
  exact VacuousZeroLt.infinitelyManyPiPrimes h
