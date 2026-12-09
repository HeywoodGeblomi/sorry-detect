module

public import Lean

open Lean Elab Command

/-!
`@[csimp]` is registered only for a kernel-checked equation `@f = @g`.
A false equation does not elaborate, so no compiler replacement is added.
A true `@[csimp]` lemma does not change kernel reduction.
-/

@[expose] public def kernelFalse : Bool := false

@[expose] public def compilerTrue : Bool := true

elab "reject_false_csimp" : command => do
  let saved ← get
  let envBefore ← getEnv
  try
    elabCommand (← `(command|
      @[csimp] public theorem kernelFalse_eq_true : kernelFalse = compilerTrue := rfl))
  catch _ => pure ()
  let envAfter ← getEnv
  set saved
  setEnv envBefore
  let mut found := false
  for (n, _) in envAfter.constants.map₂.toList do
    if n.toString.endsWith "kernelFalse_eq_true" then
      found := true
  if found then
    throwError "csimp accepted a false replacement"
  else
    logInfo "csimp rejected the false equation"

reject_false_csimp

@[csimp] public theorem compilerTrue_refl : compilerTrue = compilerTrue := rfl

theorem kernelFalse_eq_false : kernelFalse = false := rfl

#print axioms kernelFalse_eq_false
