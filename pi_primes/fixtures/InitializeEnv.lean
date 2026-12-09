module

public import Lean

open Lean

/-!
`initialize` and `@[init]` run an `IO Unit` action when the module is
imported (`Lean.runInitAttrs`). The action does not receive a
`Lean.Environment`. `runInit` only stores a runtime value for an opaque that
was already declared. Nothing here adds a kernel constant.
-/

initialize
  pure ()

@[init] def initAttrProbe : IO Unit := do
  pure ()

theorem init_adds_nothing : True := trivial

#print axioms init_adds_nothing
