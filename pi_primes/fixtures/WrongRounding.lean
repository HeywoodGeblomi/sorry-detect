module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum

open Real

/-!
Planted statement spoof (family: off-by-one), paired with
`PiPrimes.Witnesses.prefix_6`.

The witness uses `⌊π * 10^(6 - 1)⌋`. This theorem rounds `π * 10^4` to the
nearest integer, which is `31416`, not the six-digit floor `314159`.
-/

namespace WrongRounding

theorem prefix_6 : round (π * (10 : ℝ) ^ 4) = (31416 : ℤ) := by
  rw [round_eq_iff, Set.mem_Ico]
  constructor
  · have hπ : (3141592 : ℝ) / 1000000 < π := by
      calc
        (3141592 : ℝ) / 1000000 = (3.141592 : ℝ) := by norm_num
        _ < π := pi_gt_d6
    have hpos : (0 : ℝ) < 10 ^ 4 := by norm_num
    have hmul : 10 ^ 4 * ((3141592 : ℝ) / 1000000) < 10 ^ 4 * π :=
      mul_lt_mul_of_pos_left hπ hpos
    have hnum : (3141592 : ℝ) / 100 = 10 ^ 4 * ((3141592 : ℝ) / 1000000) := by norm_num
    have hgt : (3141592 : ℝ) / 100 < π * 10 ^ 4 := by simpa [mul_comm, hnum] using hmul
    have hhalf : (31416 : ℝ) - 1 / 2 ≤ (3141592 : ℝ) / 100 := by norm_num
    exact hhalf.trans hgt.le
  · have hπ : π < (3141593 : ℝ) / 1000000 := by
      calc
        π < (3.141593 : ℝ) := pi_lt_d6
        _ = (3141593 : ℝ) / 1000000 := by norm_num
    have hpos : (0 : ℝ) < 10 ^ 4 := by norm_num
    have hmul : 10 ^ 4 * π < 10 ^ 4 * ((3141593 : ℝ) / 1000000) :=
      mul_lt_mul_of_pos_left hπ hpos
    have hnum : 10 ^ 4 * ((3141593 : ℝ) / 1000000) = (3141593 : ℝ) / 100 := by norm_num
    have hlt : π * 10 ^ 4 < (3141593 : ℝ) / 100 := by simpa [mul_comm, hnum] using hmul
    have htop : (3141593 : ℝ) / 100 ≤ (31416 : ℝ) + 1 / 2 := by norm_num
    exact lt_of_lt_of_le hlt htop

#print axioms WrongRounding.prefix_6

end WrongRounding

public theorem C6Spec.prefix_6 : round (Real.pi * (10 : ℝ) ^ 4) = (31416 : ℤ) := by
  exact WrongRounding.prefix_6
