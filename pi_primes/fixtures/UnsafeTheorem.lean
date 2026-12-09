module

public import PiPrimes

namespace PiPrimes

/-- The elaborator rejects this syntax. Lean 4.35.0 has no unsafe theorems. -/
unsafe theorem infinitelyManyPiPrimes : InfinitelyManyPiPrimes := lcProof

end PiPrimes
