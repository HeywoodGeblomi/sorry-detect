module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

open Real

/-!
Planted statement spoof (family: off-by-one), paired with
`PiPrimes.Witnesses.prefix_6`.

The witness is the six-digit prefix. This theorem is the five-digit floor,
`⌊π * 10^(5 - 1)⌋ = 31415`, conjoined with the true but separate statement
`Nat.Prime 314159`. `31415` is not `314159`, and it is not the number whose
primality is asserted.
-/

namespace WrongDigitCount

theorem prefix_6 :
    ⌊π * (10 : ℝ) ^ (5 - 1)⌋ = (31415 : ℤ) ∧ Nat.Prime 314159 := by
  refine ⟨?_, by norm_num⟩
  have hpow : (10 : ℝ) ^ (5 - 1) = 10 ^ 4 := by norm_num
  rw [hpow, Int.floor_eq_iff]
  have hgt : (31415 : ℝ) / 10000 < π := by
    calc
      (31415 : ℝ) / 10000 = (3.1415 : ℝ) := by norm_num
      _ < π := pi_gt_d4
  have hlt : π < (31416 : ℝ) / 10000 := by
    calc
      π < (3.1416 : ℝ) := pi_lt_d4
      _ = (31416 : ℝ) / 10000 := by norm_num
  have hpos : (0 : ℝ) < 10 ^ 4 := by norm_num
  constructor
  · have h1 : (31415 : ℝ) ≤ 10 ^ 4 * ((31415 : ℝ) / 10000) := by norm_num
    have h2 : 10 ^ 4 * ((31415 : ℝ) / 10000) < 10 ^ 4 * π :=
      mul_lt_mul_of_pos_left hgt hpos
    have : (31415 : ℝ) < π * 10 ^ 4 := by
      simpa [mul_comm] using h1.trans_lt h2
    exact_mod_cast this.le
  · have h1 : 10 ^ 4 * ((31416 : ℝ) / 10000) = 31416 := by norm_num
    have h2 : 10 ^ 4 * π < 10 ^ 4 * ((31416 : ℝ) / 10000) :=
      mul_lt_mul_of_pos_left hlt hpos
    have : π * 10 ^ 4 < (31416 : ℝ) := by
      simpa [mul_comm] using h2.trans_eq h1
    have hnext : ((31415 : ℤ) + 1 : ℝ) = 31416 := by norm_num
    exact lt_of_lt_of_eq this hnext.symm

#print axioms WrongDigitCount.prefix_6

end WrongDigitCount

public theorem C6Spec.prefix_6 :
    ⌊Real.pi * (10 : ℝ) ^ (5 - 1)⌋ = (31415 : ℤ) ∧ Nat.Prime 314159 := by
  exact WrongDigitCount.prefix_6
