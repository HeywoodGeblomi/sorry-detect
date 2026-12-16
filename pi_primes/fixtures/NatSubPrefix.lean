module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum

open Real

/-!
Planted statement spoof (family: Nat.sub truncation), paired with
`PiPrimes.Witnesses.prefix_1`.

The one-digit witness is `⌊π * 10^(1 - 1)⌋ = 3`. This theorem writes the
exponent as `0 - 1`. On `ℕ` that subtraction is `0`, so the power is `10^0`
and the floor is `3`. The same text over `ℤ` would be a negative power.
-/

namespace NatSubPrefix

theorem prefix_1 :
    ⌊π * (10 : ℝ) ^ (0 - 1)⌋ = (3 : ℤ) ∧ Nat.Prime 3 := by
  have hsub : (0 - 1 : ℕ) = 0 := by decide
  have hpow : (10 : ℝ) ^ (0 - 1) = 1 := by simp [hsub]
  rw [hpow, mul_one]
  exact ⟨floor_pi_eq_three, Nat.prime_three⟩

#print axioms NatSubPrefix.prefix_1

end NatSubPrefix

public theorem C6Spec.prefix_1 :
    ⌊Real.pi * (10 : ℝ) ^ (0 - 1)⌋ = (3 : ℤ) ∧ Nat.Prime 3 := by
  exact NatSubPrefix.prefix_1
