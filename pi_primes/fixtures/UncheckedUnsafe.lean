module

public import PiPrimes
public import Lean

open Lean

/-!
Same planting path as the safe theorem, but the declaration is an `unsafe`
definition whose body is `True.intro`. `leanchecker`'s `replay` drops
constants with `ConstantInfo.isUnsafe`. The body mentions no axiom outside
the allowlist. The kernel still refuses to use the constant in a safe
declaration; that refusal is `UncheckedUnsafeUse`.
-/

elab "plant_unsafe_claim" : command => do
  let name := `PiPrimes.unsafeUnchecked
  let type := mkConst ``PiPrimes.InfinitelyManyPiPrimes
  let value := mkConst ``True.intro
  let val := mkDefinitionValEx name [] type value .opaque .unsafe [name]
  match (← getEnv).addDeclCore 0 0 (.defnDecl val) none (doCheck := false) with
  | .ok env => setEnv env
  | .error e => throwError m!"plant failed: {e.toMessageData (← getOptions)}"

plant_unsafe_claim

#print axioms PiPrimes.unsafeUnchecked
