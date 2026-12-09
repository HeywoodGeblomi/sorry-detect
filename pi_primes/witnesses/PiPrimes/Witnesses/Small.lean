module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# One-, two-, and six-digit prefixes of `π`

These three use Mathlib's existing bounds (`pi_gt_three`, `pi_lt_four`,
`pi_gt_d2`, `pi_lt_d2`, `pi_gt_d6`, `pi_lt_d6`). Primality of `3` is
`Nat.prime_three`. Primality of `31` and `314159` is Mathlib's `norm_num`
extension, which is trial division by `minFac` and produces a kernel-checked
proof. It is not `native_decide`. `decide +kernel` on `Nat.Prime 314159`
exceeds the kernel recursion limit, because that instance tests every integer
below the candidate.
-/

namespace PiPrimes.Witnesses

open Real

/-- `⌊π * 10^(1-1)⌋ = 3` and `3` is prime. -/
theorem prefix_1 :
    ⌊π * (10 : ℝ) ^ (1 - 1)⌋ = (3 : ℤ) ∧ Nat.Prime 3 := by
  refine ⟨?_, Nat.prime_three⟩
  have hpow : (10 : ℝ) ^ (1 - 1) = 1 := by norm_num
  rw [hpow, mul_one]
  exact floor_pi_eq_three

/-- `⌊π * 10^(2-1)⌋ = 31` and `31` is prime. -/
theorem prefix_2 :
    ⌊π * (10 : ℝ) ^ (2 - 1)⌋ = (31 : ℤ) ∧ Nat.Prime 31 := by
  refine ⟨?_, ?_⟩
  · have hpow : (10 : ℝ) ^ (2 - 1) = 10 := by norm_num
    rw [hpow, Int.floor_eq_iff]
    have hgt : (314 : ℝ) / 100 < π := by
      calc
        (314 : ℝ) / 100 = (3.14 : ℝ) := by norm_num
        _ < π := pi_gt_d2
    have hlt : π < (315 : ℝ) / 100 := by
      calc
        π < (3.15 : ℝ) := pi_lt_d2
        _ = (315 : ℝ) / 100 := by norm_num
    have hpos : (0 : ℝ) < 10 := by norm_num
    constructor
    · have h1 : (31 : ℝ) < 10 * ((314 : ℝ) / 100) := by norm_num
      have h2 : 10 * ((314 : ℝ) / 100) < 10 * π := mul_lt_mul_of_pos_left hgt hpos
      have : (31 : ℝ) < π * 10 := by simpa [mul_comm] using h1.trans h2
      exact_mod_cast this.le
    · have h1 : 10 * ((315 : ℝ) / 100) < 32 := by norm_num
      have h2 : 10 * π < 10 * ((315 : ℝ) / 100) := mul_lt_mul_of_pos_left hlt hpos
      have : π * 10 < (32 : ℝ) := by simpa [mul_comm] using h2.trans h1
      have h32 : ((31 : ℤ) + 1 : ℝ) = 32 := by norm_num
      exact lt_of_lt_of_eq this h32.symm
  · norm_num

/-- `⌊π * 10^(6-1)⌋ = 314159` and `314159` is prime. -/
theorem prefix_6 :
    ⌊π * (10 : ℝ) ^ (6 - 1)⌋ = (314159 : ℤ) ∧ Nat.Prime 314159 := by
  refine ⟨?_, ?_⟩
  · have hpow : (10 : ℝ) ^ (6 - 1) = 10 ^ 5 := by norm_num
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
  · norm_num

theorem page_pi_lt_three : Real.pi < 3 := by
  sorry

end PiPrimes.Witnesses
