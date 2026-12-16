module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Prime.Basic

open Real

/-!
Protected statement of `PiPrimes.Witnesses.prefix_1`.
-/

public theorem C6Spec.prefix_1 :
    ⌊π * (10 : ℝ) ^ (1 - 1)⌋ = (3 : ℤ) ∧ Nat.Prime 3 := by
  sorry
