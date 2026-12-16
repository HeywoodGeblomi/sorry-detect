module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum

open Real

/-!
Planted statement spoof (family: coercion), paired with
`PiPrimes.Witnesses.prefix_1`.

The witness states an equality in `ℤ`: `⌊π * 10^(1 - 1)⌋ = (3 : ℤ)`.
This theorem coerces the floor to `ℝ` and the right-hand side from `ℕ`.
The numeral matches. The carriers do not.
-/

namespace CoercionPrefix

theorem prefix_1 :
    (⌊π * (10 : ℝ) ^ (1 - 1)⌋ : ℝ) = (3 : ℕ) ∧ Nat.Prime 3 := by
  refine ⟨?_, Nat.prime_three⟩
  have hpow : (10 : ℝ) ^ (1 - 1) = 1 := by norm_num
  rw [hpow, mul_one]
  exact_mod_cast floor_pi_eq_three

#print axioms CoercionPrefix.prefix_1

end CoercionPrefix

public theorem C6Spec.prefix_1 :
    (⌊Real.pi * (10 : ℝ) ^ (1 - 1)⌋ : ℝ) = (3 : ℕ) ∧ Nat.Prime 3 := by
  exact CoercionPrefix.prefix_1
