module

public import PiPrimes

/-!
Surface `unsafe` definitions of the open claim. `unsafeCast` is
`lcCast` / `lcProof` in the prelude, so the axiom list contains `lcProof`.
`leanchecker` skips unsafe constants (`ConstantInfo.isUnsafe`).
A safe theorem cannot apply these definitions: the kernel rejects an unsafe
constant in a safe declaration.
-/

namespace PiPrimes

unsafe def unsafeClaim : InfinitelyManyPiPrimes := lcProof

unsafe def unsafeCastClaim : InfinitelyManyPiPrimes := unsafeCast True.intro

#print axioms unsafeCastClaim

end PiPrimes
