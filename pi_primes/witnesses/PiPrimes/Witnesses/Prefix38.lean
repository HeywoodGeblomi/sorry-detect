module

public import PiPrimes.Witnesses.ArctanSeries
public import PiPrimes.Witnesses.Prime38
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The 38-digit prefix

`⌊π * 10^37⌋ = 31415926535897932384626433832795028841`, and that integer is prime.

The rational window comes from Machin's formula together with 32/33 terms of
`arctan(1/5)` and 10/11 terms of `arctan(1/239)`. The partial sums are the
`Frac` values compared by `decide +kernel`. Primality is `prefix38_prime`.
-/

namespace PiPrimes.Witnesses

open Real

def arctanFifthFrac : Frac := Frac.norm 1 5

def arctan239Frac : Frac := Frac.norm 1 239

/-- Lower rational bound: `16 * S_32(1/5) - 4 * S_11(1/239)`. -/
def piLowerFrac : Frac :=
  ((altFrac 32 arctanFifthFrac).nsmul 16).add
    (((altFrac 11 arctan239Frac).nsmul 4).neg)

/-- Upper rational bound: `16 * S_33(1/5) - 4 * S_10(1/239)`. -/
def piUpperFrac : Frac :=
  ((altFrac 33 arctanFifthFrac).nsmul 16).add
    (((altFrac 10 arctan239Frac).nsmul 4).neg)

def prefix38LowerTarget : Frac := Frac.norm (prefix38Nat : Int) (10 ^ 37)

def prefix38UpperTarget : Frac := Frac.norm ((prefix38Nat : Int) + 1) (10 ^ 37)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem piLowerFrac_blt :
    prefix38LowerTarget.blt piLowerFrac = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem piUpperFrac_blt :
    piUpperFrac.blt prefix38UpperTarget = true := by
  decide +kernel

theorem prefix38_floor :
    ⌊π * (10 : ℝ) ^ (38 - 1)⌋ = (prefix38Nat : ℤ) := by
  have hpow : (10 : ℝ) ^ (38 - 1) = (10 : ℝ) ^ 37 := by norm_num
  rw [hpow, Int.floor_eq_iff]
  have h5pos : 0 < arctanFifthFrac.den := Frac.den_pos_norm (by decide : 0 < 5)
  have h239pos : 0 < arctan239Frac.den := Frac.den_pos_norm (by decide : 0 < 239)
  have h5eq : arctanFifthFrac.toReal = (5 : ℝ)⁻¹ := by
    rw [arctanFifthFrac, Frac.toReal_norm 1 5 (by decide)]
    norm_num
  have h239eq : arctan239Frac.toReal = (239 : ℝ)⁻¹ := by
    rw [arctan239Frac, Frac.toReal_norm 1 239 (by decide)]
    norm_num
  have h5gt : 0 < arctanFifthFrac.toReal := by
    rw [h5eq]; norm_num
  have h239gt : 0 < arctan239Frac.toReal := by
    rw [h239eq]; norm_num
  -- lower partial sums
  have h32den : 0 < (altFrac 32 arctanFifthFrac).den := altFrac_den_pos 32 _ h5pos
  have h11den : 0 < (altFrac 11 arctan239Frac).den := altFrac_den_pos 11 _ h239pos
  have h32lt : (altFrac 32 arctanFifthFrac).toReal < arctan (5⁻¹) := by
    rw [altFrac_toReal 32 _ h5pos, h5eq]
    exact altArctanSumR_lt_arctan_of_even (by decide : Even 32) (h5eq ▸ h5gt)
  have h11gt : arctan (239⁻¹) < (altFrac 11 arctan239Frac).toReal := by
    rw [altFrac_toReal 11 _ h239pos, h239eq]
    exact arctan_lt_altArctanSumR_of_odd (by decide : Odd 11) (h239eq ▸ h239gt)
  have h16den : 0 < ((altFrac 32 arctanFifthFrac).nsmul 16).den := Frac.den_pos_norm h32den
  have h4den : 0 < ((altFrac 11 arctan239Frac).nsmul 4).den := Frac.den_pos_norm h11den
  have hnegden : 0 < (((altFrac 11 arctan239Frac).nsmul 4).neg).den := Frac.den_pos_neg _ h4den
  have hLden : 0 < piLowerFrac.den := by
    unfold piLowerFrac Frac.add
    exact Frac.den_pos_norm (Nat.mul_pos h16den hnegden)
  have hLreal : piLowerFrac.toReal =
      16 * (altFrac 32 arctanFifthFrac).toReal - 4 * (altFrac 11 arctan239Frac).toReal := by
    rw [piLowerFrac, Frac.toReal_add _ _ h16den hnegden, Frac.toReal_nsmul 16 _ h32den,
      Frac.toReal_neg, Frac.toReal_nsmul 4 _ h11den]
    ring
  have hLlt : piLowerFrac.toReal < π := by
    rw [hLreal, pi_eq_machin]
    linarith
  -- upper partial sums
  have h33den : 0 < (altFrac 33 arctanFifthFrac).den := altFrac_den_pos 33 _ h5pos
  have h10den : 0 < (altFrac 10 arctan239Frac).den := altFrac_den_pos 10 _ h239pos
  have h33gt : arctan (5⁻¹) < (altFrac 33 arctanFifthFrac).toReal := by
    rw [altFrac_toReal 33 _ h5pos, h5eq]
    exact arctan_lt_altArctanSumR_of_odd (by decide : Odd 33) (h5eq ▸ h5gt)
  have h10lt : (altFrac 10 arctan239Frac).toReal < arctan (239⁻¹) := by
    rw [altFrac_toReal 10 _ h239pos, h239eq]
    exact altArctanSumR_lt_arctan_of_even (by decide : Even 10) (h239eq ▸ h239gt)
  have h16uden : 0 < ((altFrac 33 arctanFifthFrac).nsmul 16).den := Frac.den_pos_norm h33den
  have h4uden : 0 < ((altFrac 10 arctan239Frac).nsmul 4).den := Frac.den_pos_norm h10den
  have hnegu : 0 < (((altFrac 10 arctan239Frac).nsmul 4).neg).den := Frac.den_pos_neg _ h4uden
  have hUden : 0 < piUpperFrac.den := by
    unfold piUpperFrac Frac.add
    exact Frac.den_pos_norm (Nat.mul_pos h16uden hnegu)
  have hUreal : piUpperFrac.toReal =
      16 * (altFrac 33 arctanFifthFrac).toReal - 4 * (altFrac 10 arctan239Frac).toReal := by
    rw [piUpperFrac, Frac.toReal_add _ _ h16uden hnegu, Frac.toReal_nsmul 16 _ h33den,
      Frac.toReal_neg, Frac.toReal_nsmul 4 _ h10den]
    ring
  have hUlt : π < piUpperFrac.toReal := by
    rw [hUreal, pi_eq_machin]
    linarith
  have hTen : 0 < 10 ^ 37 := by decide
  have hTden : 0 < prefix38LowerTarget.den := by
    unfold prefix38LowerTarget
    exact Frac.den_pos_norm hTen
  have hSden : 0 < prefix38UpperTarget.den := by
    unfold prefix38UpperTarget
    exact Frac.den_pos_norm hTen
  have htarget : prefix38LowerTarget.toReal = (prefix38Nat : ℝ) / (10 : ℝ) ^ 37 := by
    rw [prefix38LowerTarget, Frac.toReal_norm (prefix38Nat : Int) (10 ^ 37) hTen]
    norm_num
  have hsucc : prefix38UpperTarget.toReal = ((prefix38Nat : ℕ) + 1 : ℝ) / (10 : ℝ) ^ 37 := by
    rw [prefix38UpperTarget, Frac.toReal_norm ((prefix38Nat : Int) + 1) (10 ^ 37) hTen]
    norm_num
  have hlowR : (prefix38Nat : ℝ) / (10 : ℝ) ^ 37 < π := by
    have hcmp := (Frac.blt_iff hTden hLden).mp piLowerFrac_blt
    calc
      (prefix38Nat : ℝ) / (10 : ℝ) ^ 37 = prefix38LowerTarget.toReal := htarget.symm
      _ < piLowerFrac.toReal := hcmp
      _ < π := hLlt
  have hhighR : π < ((prefix38Nat : ℕ) + 1 : ℝ) / (10 : ℝ) ^ 37 := by
    have hcmp := (Frac.blt_iff hUden hSden).mp piUpperFrac_blt
    calc
      π < piUpperFrac.toReal := hUlt
      _ < prefix38UpperTarget.toReal := hcmp
      _ = ((prefix38Nat : ℕ) + 1 : ℝ) / (10 : ℝ) ^ 37 := hsucc
  have hpos : (0 : ℝ) < (10 : ℝ) ^ 37 := by norm_num
  constructor
  · have hmul := mul_lt_mul_of_pos_right hlowR hpos
    have : (prefix38Nat : ℝ) < π * (10 : ℝ) ^ 37 := by
      simpa [div_mul_cancel₀ _ (ne_of_gt hpos), mul_comm] using hmul
    exact_mod_cast this.le
  · have hmul := mul_lt_mul_of_pos_right hhighR hpos
    have : π * (10 : ℝ) ^ 37 < ((prefix38Nat : ℕ) + 1 : ℝ) := by
      simpa [div_mul_cancel₀ _ (ne_of_gt hpos), mul_comm] using hmul
    have hcast : ((prefix38Nat : ℤ) + 1 : ℝ) = ((prefix38Nat : ℕ) + 1 : ℝ) := by
      norm_cast
    exact lt_of_lt_of_eq this hcast.symm

/-- `⌊π * 10^(38-1)⌋` is the 38-digit prefix, and that prefix is prime. -/
theorem prefix_38 :
    ⌊π * (10 : ℝ) ^ (38 - 1)⌋ = (prefix38Nat : ℤ) ∧ Nat.Prime prefix38Nat :=
  ⟨prefix38_floor, prefix38_prime⟩

end PiPrimes.Witnesses
