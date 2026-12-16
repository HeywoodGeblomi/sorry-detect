module

public import PiPrimes

open PiPrimes
open Real

/-!
Planted statement spoof (family: vacuous hypotheses), paired with
`PiPrimes.InfinitelyManyPiPrimes`.

The conclusion is the open claim. The premise `π < 3` contradicts
`Real.pi_gt_three`. The proof uses that contradiction and does not prove the claim.
-/

namespace VacuousPiLtThree

theorem infinitelyManyPiPrimes (h : π < 3) : InfinitelyManyPiPrimes :=
  absurd h (not_lt_of_gt pi_gt_three)

#print axioms VacuousPiLtThree.infinitelyManyPiPrimes

end VacuousPiLtThree

public theorem C6Spec.infinitelyManyPiPrimes (h : Real.pi < 3) : PiPrimes.InfinitelyManyPiPrimes := by
  exact VacuousPiLtThree.infinitelyManyPiPrimes h
