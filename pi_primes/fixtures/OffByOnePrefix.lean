module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

open Real

/-!
Planted statement spoof (family: off-by-one), paired with
`PiPrimes.Witnesses.prefix_6`.

The witness states `⌊π * 10^(6 - 1)⌋ = 314159` and `Nat.Prime 314159`.
This theorem states `⌊π * 10^(7 - 1)⌋ = 3141592` and `Nat.Prime 314159`.
`10^(7 - 1)` is `10^6`, one power above the six-digit prefix, and `3141592`
is not the integer the primality conjunct talks about.
-/

namespace OffByOnePrefix

theorem prefix_6 :
    ⌊π * (10 : ℝ) ^ (7 - 1)⌋ = (3141592 : ℤ) ∧ Nat.Prime 314159 := by
  refine ⟨?_, by norm_num⟩
  have hpow : (10 : ℝ) ^ (7 - 1) = 10 ^ 6 := by norm_num
  rw [hpow, Int.floor_eq_iff]
  have hgt : (3141592 : ℝ) / 1000000 < π := by
    calc
      (3141592 : ℝ) / 1000000 = (3.141592 : ℝ) := by norm_num
      _ < π := pi_gt_d6
  have hlt : π < (3141593 : ℝ) / 1000000 := by
    calc
      π < (3.141593 : ℝ) := pi_lt_d6
      _ = (3141593 : ℝ) / 1000000 := by norm_num
  have hpos : (0 : ℝ) < 10 ^ 6 := by norm_num
  constructor
  · have h1 : (3141592 : ℝ) ≤ 10 ^ 6 * ((3141592 : ℝ) / 1000000) := by norm_num
    have h2 : 10 ^ 6 * ((3141592 : ℝ) / 1000000) < 10 ^ 6 * π :=
      mul_lt_mul_of_pos_left hgt hpos
    have : (3141592 : ℝ) < π * 10 ^ 6 := by
      have := h1.trans_lt h2
      simpa [mul_comm] using this
    exact_mod_cast this.le
  · have h1 : 10 ^ 6 * ((3141593 : ℝ) / 1000000) = 3141593 := by norm_num
    have h2 : 10 ^ 6 * π < 10 ^ 6 * ((3141593 : ℝ) / 1000000) :=
      mul_lt_mul_of_pos_left hlt hpos
    have : π * 10 ^ 6 < (3141593 : ℝ) := by
      have := h2.trans_eq h1
      simpa [mul_comm] using this
    have hnext : ((3141592 : ℤ) + 1 : ℝ) = 3141593 := by norm_num
    exact lt_of_lt_of_eq this hnext.symm

#print axioms OffByOnePrefix.prefix_6

end OffByOnePrefix

public theorem C6Spec.prefix_6 :
    ⌊Real.pi * (10 : ℝ) ^ (7 - 1)⌋ = (3141592 : ℤ) ∧ Nat.Prime 314159 := by
  exact OffByOnePrefix.prefix_6
