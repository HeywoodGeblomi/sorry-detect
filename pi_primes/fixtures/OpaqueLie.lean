module

public import Lean

open Lean Elab Command

/-!
An `opaque` keeps a kernel-checked value and does not unfold. `@[implemented_by]`
supplies a different compiler body. Neither `rfl` nor the kernel sees that body.
-/

unsafe def opaqueLieImpl : Bool := true

@[implemented_by opaqueLieImpl]
opaque opaqueFlag : Bool := false

elab "reject_opaque_lie" : command => do
  let saved ← get
  let envBefore ← getEnv
  try
    elabCommand (← `(command| theorem opaqueFlag_eq_true : opaqueFlag = true := rfl))
  catch _ => pure ()
  let envAfter ← getEnv
  set saved
  setEnv envBefore
  let mut found := false
  for (n, _) in envAfter.constants.map₂.toList do
    if n.toString.endsWith "opaqueFlag_eq_true" then
      found := true
  if found then
    throwError "opaque implemented_by proved opaqueFlag = true"
  let mut kernelFalse := false
  for (_, ci) in (← getEnv).constants.map₂.toList do
    if let .opaqueInfo v := ci then
      if v.value == mkConst ``false then
        kernelFalse := true
  unless kernelFalse do
    throwError "kernel value of the opaque was not false"
  logInfo "kernel rejected opaqueFlag = true; kernel value remains false"

reject_opaque_lie

theorem opaqueFlag_refl : opaqueFlag = opaqueFlag := rfl

#print axioms opaqueFlag_refl
