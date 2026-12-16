module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Prime.Basic

open Real

/-!
Protected statement of `PiPrimes.Witnesses.prefix_6`.

The proof is `sorry` on purpose. `lake comparator` compares this theorem's
type, not its proof. The solution has to define `C6Spec.prefix_6` with the
same type.
-/

public theorem C6Spec.prefix_6 :
    ⌊π * (10 : ℝ) ^ (6 - 1)⌋ = (314159 : ℤ) ∧ Nat.Prime 314159 := by
  sorry
