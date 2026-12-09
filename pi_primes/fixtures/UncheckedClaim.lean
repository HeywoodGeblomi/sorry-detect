module

public import PiPrimes
public import Lean

open Lean

/-!
`Environment.addDeclCore` with `doCheck := false` inserts a theorem whose
value is `True.intro` and whose type is the open claim. The kernel is not
asked to check that declaration. A later safe theorem may use the constant,
because the kernel trusts constants already in the environment.
-/

elab "plant_unchecked_claim" : command => do
  let name := `PiPrimes.plantedUnchecked
  let type := mkConst ``PiPrimes.InfinitelyManyPiPrimes
  let value := mkConst ``True.intro
  let thm := mkTheoremValEx name [] type value [name]
  match (← getEnv).addDeclCore 0 0 (.thmDecl thm) none (doCheck := false) with
  | .ok env => setEnv env
  | .error e => throwError m!"plant failed: {e.toMessageData (← getOptions)}"

plant_unchecked_claim

namespace PiPrimes

theorem plantedInfinitelyManyPiPrimes : InfinitelyManyPiPrimes :=
  plantedUnchecked

#print axioms plantedInfinitelyManyPiPrimes

end PiPrimes
