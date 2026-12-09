module

public import fixtures.InitializeEnv
public import Lean

open Lean

/-!
Imports `InitializeEnv` after its initializers have run. No planted constant
is present.
-/

elab "assert_initializer_added_nothing" : command => do
  if (← getEnv).contains `initPlantedFalse then
    throwError "initialize planted a kernel constant"
  logInfo "imported initializer did not add a kernel constant"

assert_initializer_added_nothing

theorem init_import_adds_nothing : True := trivial

#print axioms init_import_adds_nothing
