module

public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Planted statement spoof (family: shadowing), paired with `PiPrimes.pi_irrational`.

`Real.pi` in this namespace is `√2`, not Mathlib's `Real.pi`. The theorem text
is `Irrational Real.pi`. It is a proof that `√2` is irrational.
-/

namespace ShadowRealPi

namespace Real

noncomputable def pi : ℝ := _root_.Real.sqrt 2

end Real

theorem pi_irrational : Irrational Real.pi := irrational_sqrt_two

#print axioms ShadowRealPi.pi_irrational

end ShadowRealPi
