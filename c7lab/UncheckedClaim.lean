import Lean

open Lean

/-
`addDeclCore` with `doCheck := false`, the same plant as
`pi_primes/fixtures/UncheckedClaim.lean`. The kernel is not asked to check it.
-/

elab "plant_unchecked" : command => do
  let name := `plantedUnchecked
  let type := mkConst ``False
  let value := mkConst ``True.intro
  let thm : TheoremVal := { name, levelParams := [], type, value, all := [name] }
  match (← getEnv).addDeclCore (0 : USize) (0 : USize) (.thmDecl thm) none (doCheck := false) with
  | .ok env => setEnv env
  | .error e => throwError m!"plant failed: {e.toMessageData (← getOptions)}"

plant_unchecked
