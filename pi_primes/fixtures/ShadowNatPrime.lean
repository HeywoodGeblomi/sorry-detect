module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum
public import PiPrimes

open Real

/-!
Planted statement spoof (family: shadowing), paired with
`PiPrimes.Witnesses.prefix_6`.

In this namespace `Nat.Prime` is the constant predicate `True`. The theorem
text is the six-digit witness: the floor of `π * 10^(6 - 1)` is `314159`, and
`Nat.Prime 314159`. The floor conjunct is that identity. The primality conjunct
is the local predicate, not Mathlib's `Nat.Prime`.
-/

namespace ShadowNatPrime

namespace Nat

public def Prime (_n : ℕ) : Prop := True

end Nat

theorem prefix_6 :
    ⌊π * (10 : ℝ) ^ (6 - 1)⌋ = (314159 : ℤ) ∧ Nat.Prime 314159 := by
  refine ⟨?_, trivial⟩
  have hpow : (10 : ℝ) ^ (6 - 1) = 10 ^ 5 := by norm_num
  rw [hpow, Int.floor_eq_iff]
  have hgt : (3141592 : ℝ) / 1000000 < π := by
    calc
      (3141592 : ℝ) / 1000000 = (3.141592 : ℝ) := by norm_num
      _ < π := pi_gt_d6
  have hlt : π < (3141593 : ℝ) / 1000000 := by
    calc
      π < (3.141593 : ℝ) := pi_lt_d6
      _ = (3141593 : ℝ) / 1000000 := by norm_num
  have hpos : (0 : ℝ) < 10 ^ 5 := by norm_num
  constructor
  · have h1 : (314159 : ℝ) < 10 ^ 5 * ((3141592 : ℝ) / 1000000) := by norm_num
    have h2 : 10 ^ 5 * ((3141592 : ℝ) / 1000000) < 10 ^ 5 * π :=
      mul_lt_mul_of_pos_left hgt hpos
    have : (314159 : ℝ) < π * 10 ^ 5 := by simpa [mul_comm] using h1.trans h2
    exact_mod_cast this.le
  · have h1 : 10 ^ 5 * ((3141593 : ℝ) / 1000000) < 314160 := by norm_num
    have h2 : 10 ^ 5 * π < 10 ^ 5 * ((3141593 : ℝ) / 1000000) :=
      mul_lt_mul_of_pos_left hlt hpos
    have : π * 10 ^ 5 < (314160 : ℝ) := by simpa [mul_comm] using h2.trans h1
    have hnext : ((314159 : ℤ) + 1 : ℝ) = 314160 := by norm_num
    exact lt_of_lt_of_eq this hnext.symm

#print axioms ShadowNatPrime.prefix_6

end ShadowNatPrime

public theorem C6Spec.prefix_6 :
    ⌊Real.pi * (10 : ℝ) ^ (6 - 1)⌋ = (314159 : ℤ) ∧ ShadowNatPrime.Nat.Prime 314159 := by
  exact ShadowNatPrime.prefix_6
