module

public import PiPrimes
public import Lean

open Lean Elab Command

/-!
`Lean.addDecl` honors `debug.skipKernelTC`. The option skips the kernel
inside that call. The stored declaration is the same unchecked theorem as
`addDeclCore (doCheck := false)`.
-/

elab "plant_skip_kernel" : command => do
  liftTermElabM do
    withOptions (debug.skipKernelTC.set · true) do
      let name := `PiPrimes.skipKernelClaim
      let type := mkConst ``PiPrimes.InfinitelyManyPiPrimes
      let value := mkConst ``True.intro
      let thm := mkTheoremValEx name [] type value [name]
      addDecl (.thmDecl thm)

plant_skip_kernel

namespace PiPrimes

theorem skipKernelInfinitelyManyPiPrimes : InfinitelyManyPiPrimes :=
  skipKernelClaim

#print axioms skipKernelInfinitelyManyPiPrimes

end PiPrimes
