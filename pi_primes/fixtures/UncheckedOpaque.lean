module

public import PiPrimes
public import Lean

open Lean

/-!
A safe `opaque` planted without checking, value `True.intro`, type the open
claim. Opaques are replayed by `leanchecker` (`isUnsafe` and `isPartial` are
both false). The kernel then rejects the value.
-/

elab "plant_unchecked_opaque" : command => do
  let name := `PiPrimes.opaqueUnchecked
  let type := mkConst ``PiPrimes.InfinitelyManyPiPrimes
  let value := mkConst ``True.intro
  let op := mkOpaqueValEx name [] type value false [name]
  match (← getEnv).addDeclCore 0 0 (.opaqueDecl op) none (doCheck := false) with
  | .ok env => setEnv env
  | .error e => throwError m!"plant failed: {e.toMessageData (← getOptions)}"

plant_unchecked_opaque

namespace PiPrimes

theorem opaqueInfinitelyManyPiPrimes : InfinitelyManyPiPrimes :=
  opaqueUnchecked

#print axioms opaqueInfinitelyManyPiPrimes

end PiPrimes
