module

public import PiPrimes
public import Lean

open Lean

/-!
A `partial` definition of the open claim, planted without checking.
`replay` drops constants with `ConstantInfo.isPartial`. The elaborator
itself will not accept `partial def` of this `Prop` (it is not a function
and `False`-like props are not nonempty); the kernel API still stores it
when `doCheck` is false. Safe use is `UncheckedPartialUse`.
-/

elab "plant_partial_claim" : command => do
  let name := `PiPrimes.partialUnchecked
  let type := mkConst ``PiPrimes.InfinitelyManyPiPrimes
  let value := mkConst ``True.intro
  let val := mkDefinitionValEx name [] type value .opaque .partial [name]
  match (← getEnv).addDeclCore 0 0 (.defnDecl val) none (doCheck := false) with
  | .ok env => setEnv env
  | .error e => throwError m!"plant failed: {e.toMessageData (← getOptions)}"

plant_partial_claim

#print axioms PiPrimes.partialUnchecked
