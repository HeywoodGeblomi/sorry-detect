module

public import Init.Data.Nat.Lemmas
public import Init.Omega

set_option exponentiation.threshold 1000000

@[expose] public section

/-!
# Balanced modular exponentiation

`Nat.powMod` is well-founded recursion. Under `decide +kernel` the kernel unfolds
that recursion one bit at a time, and the per-step cost grows sharply with the
exponent. `modexpB` is the same square-and-multiply algorithm, split so the
kernel stack stays below a few dozen frames: the exponent is cut in half by bit
length, and `x ^ (2^k)` is computed by a balanced recurrence.

The fuel is a constant (`modexpFuel = 32`). Every exponent below `2^131072`
(about 39,000 decimal digits) needs at most 22 splits, which is proved without
running the exponentiation. The kernel only evaluates `modexpB`.
-/

namespace PiPrimes.Witnesses

/-- `2^k`, by balanced squaring. Correct when `k < 2^fuel`. -/
def twoPow (k fuel : Nat) : Nat :=
  match fuel with
  | 0 => 1
  | fuel + 1 =>
    if k = 0 then 1
    else if k % 2 = 0 then
      let h := twoPow (k / 2) fuel
      h * h
    else
      let h := twoPow (k / 2) fuel
      h * h * 2

/-- Binary search for `⌊log₂ e⌋` on an interval `[lo, hi)` whose length is `2^fuel`. -/
def floorLog (e lo hi fuel : Nat) : Nat :=
  match fuel with
  | 0 => lo
  | fuel + 1 =>
    let mid := (lo + hi) / 2
    if twoPow mid 22 ≤ e then floorLog e mid hi fuel else floorLog e lo mid fuel

/-- `x ^ (2^k) % m`, balanced. Correct when `k < 2^fuel`. -/
def exp2pow (x m k fuel : Nat) : Nat :=
  match fuel with
  | 0 => x % m
  | fuel + 1 =>
    if k = 0 then x % m
    else if k % 2 = 0 then
      let y := exp2pow x m (k / 2) fuel
      exp2pow y m (k / 2) fuel
    else
      let y := exp2pow x m (k / 2) fuel
      let z := exp2pow y m (k / 2) fuel
      (z * z) % m

/-- Bit length of the split. `e = 0` is unused by `modexpB`. -/
def splitBits (e : Nat) : Nat :=
  let lg := floorLog e 0 131072 17
  if lg / 2 = 0 then 1 else lg / 2

/-- Largest fuel a split of an exponent with this `log2` can consume. -/
def fuelFromLog (n : Nat) : Nat :=
  if n = 0 then 1
  else if n = 1 then 2
  else if n = 2 then 4
  else if n = 3 then 6
  else fuelFromLog (n / 2 + 1) + 1
termination_by n

/-- Enough splits for every exponent below `2^131072`. -/
def modexpFuel : Nat := 32

/-- `a ^ e % m` with balanced recursion. See `modexpB_eq`. -/
def modexpB (a m e fuel : Nat) : Nat :=
  match fuel with
  | 0 => 1 % m
  | fuel + 1 =>
    if e = 0 then 1 % m
    else if e = 1 then a % m
    else
      let k0 := splitBits e
      let raw := twoPow k0 22
      -- Clamp so `p = 2^k ≤ e`. On every exponent below `2^131072` the
      -- unclamped power already satisfies that, so `k = k0` and `p = raw`.
      let k := if raw ≤ e then k0 else 1
      let p := if raw ≤ e then raw else 2
      let hi := e / p
      let lo := e % p
      let ph := modexpB a m hi fuel
      let raised := exp2pow ph m k 22
      let pl := modexpB a m lo fuel
      (raised * pl) % m

/-! ## Powers of two -/

theorem twoPow_eq {k fuel : Nat} (h : k < 2 ^ fuel) : twoPow k fuel = 2 ^ k := by
  induction fuel generalizing k with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by simpa using h))
    simp [twoPow, hk]
  | succ fuel ih =>
    unfold twoPow
    by_cases hk : k = 0
    · simp [hk]
    · have hdiv : k / 2 < 2 ^ fuel :=
        Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using h)
      by_cases he : k % 2 = 0
      · simp [hk, he]
        rw [ih hdiv]
        have hdouble : 2 * (k / 2) = k := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)
        calc
          2 ^ (k / 2) * 2 ^ (k / 2) = 2 ^ (k / 2 + k / 2) := by rw [← Nat.pow_add]
          _ = 2 ^ k := by rw [← Nat.two_mul, hdouble]
      · simp [hk, he]
        rw [ih hdiv]
        have hmod : k % 2 = 1 := (Nat.mod_two_ne_zero).mp he
        have hodd : 2 * (k / 2) + 1 = k := by
          have := Nat.div_add_mod k 2
          simpa [hmod, Nat.mul_comm] using this
        calc
          2 ^ (k / 2) * 2 ^ (k / 2) * 2 = 2 ^ (k / 2 + k / 2) * 2 := by rw [← Nat.pow_add]
          _ = 2 ^ (k / 2 + k / 2 + 1) := by rw [← Nat.pow_succ]
          _ = 2 ^ k := by rw [← Nat.two_mul, hodd]

theorem two_pow_double (t : Nat) :
    2 ^ t * (2 ^ t + 2 ^ t) = 2 ^ (t + t + 1) := by
  rw [← Nat.two_mul (2 ^ t), Nat.mul_left_comm, ← Nat.pow_add, ← Nat.pow_succ']

/-! ## `floorLog` is `Nat.log2` -/

theorem floorLog_step {e lo hi fuel : Nat} :
    floorLog e lo hi (fuel + 1) =
      if twoPow ((lo + hi) / 2) 22 ≤ e then
        floorLog e ((lo + hi) / 2) hi fuel
      else
        floorLog e lo ((lo + hi) / 2) fuel := by
  rfl

theorem floorLog_spec {e lo hi fuel : Nat}
    (hspan : hi = lo + 2 ^ fuel)
    (hlo : 2 ^ lo ≤ e) (hhi : e < 2 ^ hi) (hcap : hi ≤ 131072) :
    floorLog e lo hi fuel = e.log2 := by
  induction fuel generalizing lo hi with
  | zero =>
    have hhi' : hi = lo + 1 := by rw [hspan, Nat.pow_zero]
    have he0 : e ≠ 0 := by
      have hone : 1 ≤ 2 ^ lo := Nat.one_le_pow lo 2 (by decide)
      have : 1 ≤ e := Nat.le_trans hone hlo
      omega
    have hlog : e.log2 = lo := by
      rw [Nat.log2_eq_iff he0]
      refine ⟨hlo, ?_⟩
      rw [hhi'] at hhi
      simpa [Nat.pow_succ, Nat.mul_comm] using hhi
    simp [floorLog, hlog]
  | succ fuel ih =>
    rw [floorLog_step]
    have h22 : (131072 : Nat) < 2 ^ 22 := by decide
    have hmid : (lo + hi) / 2 = lo + 2 ^ fuel := by
      rw [hspan, Nat.pow_succ]
      omega
    have hlohi : lo ≤ hi := by
      rw [hspan]
      exact Nat.le_add_right _ _
    have hmid_le : (lo + hi) / 2 ≤ hi := by
      have : lo + hi ≤ hi + hi := Nat.add_le_add hlohi (Nat.le_refl hi)
      have hd := Nat.div_le_div_right (c := 2) this
      have hcancel : (hi + hi) / 2 = hi := by
        rw [← Nat.two_mul, Nat.mul_div_cancel_left _ (by decide)]
      rwa [hcancel] at hd
    have hmid_lt : (lo + hi) / 2 < 2 ^ 22 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hmid_le hcap) h22
    have hpow : twoPow ((lo + hi) / 2) 22 = 2 ^ ((lo + hi) / 2) := twoPow_eq hmid_lt
    split
    · rename_i hc
      have hle : 2 ^ ((lo + hi) / 2) ≤ e := by
        rw [← hpow]
        exact hc
      apply ih
      · rw [hmid, hspan, Nat.pow_succ]
        omega
      · exact hle
      · exact hhi
      · exact hcap
    · rename_i hc
      have hlt : e < 2 ^ ((lo + hi) / 2) := by
        rw [hpow] at hc
        exact Nat.lt_of_not_ge hc
      apply ih hmid hlo hlt
      · exact Nat.le_trans hmid_le hcap

theorem floorLog_eq_log2 {e : Nat} (he : 1 ≤ e) (h : e < 2 ^ 131072) :
    floorLog e 0 131072 17 = e.log2 := by
  have h17 : (2 : Nat) ^ 17 = 131072 := by decide
  apply floorLog_spec
  · rw [Nat.zero_add, h17]
  · simpa [Nat.pow_zero] using he
  · exact h
  · exact Nat.le_refl _

/-! ## Balanced `2^k` power -/

theorem exp2pow_eq {x m k fuel : Nat} (hf : k < 2 ^ fuel) :
    exp2pow x m k fuel % m = x ^ (2 ^ k) % m := by
  induction fuel generalizing x k with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by simpa using hf))
    simp [exp2pow, hk, Nat.pow_zero]
  | succ fuel ih =>
    have hdiv : k / 2 < 2 ^ fuel :=
      Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hf)
    unfold exp2pow
    by_cases hk : k = 0
    · simp [hk, Nat.pow_zero]
    · by_cases he : k % 2 = 0
      · simp only [hk, he, ↓reduceIte]
        let y := exp2pow x m (k / 2) fuel
        have hy : y % m = x ^ (2 ^ (k / 2)) % m := ih hdiv
        have hz : exp2pow y m (k / 2) fuel % m = y ^ (2 ^ (k / 2)) % m := ih hdiv
        have hdouble : 2 * (k / 2) = k := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)
        calc
          exp2pow y m (k / 2) fuel % m = y ^ (2 ^ (k / 2)) % m := hz
          _ = (y % m) ^ (2 ^ (k / 2)) % m := by rw [Nat.pow_mod]
          _ = (x ^ (2 ^ (k / 2)) % m) ^ (2 ^ (k / 2)) % m := by rw [hy]
          _ = (x ^ (2 ^ (k / 2))) ^ (2 ^ (k / 2)) % m := by rw [← Nat.pow_mod]
          _ = x ^ (2 ^ (k / 2) * 2 ^ (k / 2)) % m := by rw [← Nat.pow_mul]
          _ = x ^ (2 ^ k) % m := by rw [← Nat.pow_add, ← Nat.two_mul, hdouble]
      · simp only [hk, he, ↓reduceIte]
        let y := exp2pow x m (k / 2) fuel
        let z := exp2pow y m (k / 2) fuel
        have hy : y % m = x ^ (2 ^ (k / 2)) % m := ih hdiv
        have hz : z % m = y ^ (2 ^ (k / 2)) % m := ih hdiv
        have hmod : k % 2 = 1 := (Nat.mod_two_ne_zero).mp he
        have hodd : 2 * (k / 2) + 1 = k := by
          have := Nat.div_add_mod k 2
          simpa [hmod, Nat.mul_comm] using this
        have hzz : (z * z) % m = (z % m * (z % m)) % m := by
          rw [Nat.mul_mod]
        calc
          (z * z) % m % m = (z * z) % m := by rw [Nat.mod_mod]
          _ = (z % m * (z % m)) % m := hzz
          _ = (y ^ (2 ^ (k / 2)) % m * (y ^ (2 ^ (k / 2)) % m)) % m := by rw [hz]
          _ = (y ^ (2 ^ (k / 2)) * y ^ (2 ^ (k / 2))) % m := by rw [← Nat.mul_mod]
          _ = y ^ (2 ^ (k / 2) + 2 ^ (k / 2)) % m := by rw [← Nat.pow_add]
          _ = (y % m) ^ (2 ^ (k / 2) + 2 ^ (k / 2)) % m := by rw [Nat.pow_mod]
          _ = (x ^ (2 ^ (k / 2)) % m) ^ (2 ^ (k / 2) + 2 ^ (k / 2)) % m := by rw [hy]
          _ = (x ^ (2 ^ (k / 2))) ^ (2 ^ (k / 2) + 2 ^ (k / 2)) % m := by rw [← Nat.pow_mod]
          _ = x ^ (2 ^ (k / 2) * (2 ^ (k / 2) + 2 ^ (k / 2))) % m := by rw [← Nat.pow_mul]
          _ = x ^ (2 ^ k) % m := by
                have hsum :
                    2 ^ (k / 2) * (2 ^ (k / 2) + 2 ^ (k / 2)) = 2 ^ (k / 2 + k / 2 + 1) :=
                  two_pow_double (k / 2)
                have hkpow : k / 2 + k / 2 + 1 = k := by
                  rw [← Nat.two_mul, hodd]
                rw [hsum, hkpow]

theorem floorLog_lt_top {e lo hi fuel : Nat}
    (hspan : hi = lo + 2 ^ fuel) (hpos : lo < hi) :
    floorLog e lo hi fuel < hi := by
  induction fuel generalizing lo hi with
  | zero =>
    have hhi : hi = lo + 1 := by rw [hspan, Nat.pow_zero]
    simp [floorLog, hhi]
  | succ fuel ih =>
    rw [floorLog_step]
    have hmid : (lo + hi) / 2 = lo + 2 ^ fuel := by
      rw [hspan, Nat.pow_succ]
      omega
    split
    · apply ih
      · rw [hmid, hspan, Nat.pow_succ]
        omega
      · have hmid_lt : (lo + hi) / 2 < hi := by omega
        omega
    · have hlt := ih hmid (by omega)
      exact Nat.lt_of_lt_of_le hlt (by
        have : (lo + hi) / 2 ≤ hi := by omega
        exact this)

theorem splitBits_ge_one (e : Nat) : 1 ≤ splitBits e := by
  simp only [splitBits]
  by_cases h : floorLog e 0 131072 17 / 2 = 0
  · simp [h]
  · simp [h]
    omega

theorem splitBits_lt (e : Nat) : splitBits e < 2 ^ 22 := by
  simp only [splitBits]
  by_cases h : floorLog e 0 131072 17 / 2 = 0
  · simp [h]
  · simp [h]
    have hlog : floorLog e 0 131072 17 < 131072 :=
      floorLog_lt_top (e := e) (lo := 0) (hi := 131072) (fuel := 17)
        (by decide) (by decide)
    omega

theorem split_raw_ge_two (e : Nat) : 2 ≤ twoPow (splitBits e) 22 := by
  have hpow : twoPow (splitBits e) 22 = 2 ^ splitBits e := twoPow_eq (splitBits_lt e)
  have hge : 2 ^ 1 ≤ 2 ^ splitBits e :=
    Nat.pow_le_pow_right (by decide) (splitBits_ge_one e)
  simpa [hpow, Nat.pow_one] using hge

/-- Split count of `e`, using the same base as `modexpB`. -/
def splits (e : Nat) : Nat :=
  if e = 0 then 0
  else if e = 1 then 1
  else
    let raw := twoPow (splitBits e) 22
    let p := if raw ≤ e then raw else 2
    max (splits (e / p)) (splits (e % p)) + 1
termination_by e
decreasing_by
  all_goals
    have hraw : 2 ≤ twoPow (splitBits e) 22 := split_raw_ge_two e
    have hp : 2 ≤ (if twoPow (splitBits e) 22 ≤ e then twoPow (splitBits e) 22 else 2) := by
      split
      · exact hraw
      · decide
    have hpe : (if twoPow (splitBits e) 22 ≤ e then twoPow (splitBits e) 22 else 2) ≤ e := by
      split
      · assumption
      · omega
    have hp0 : 0 < (if twoPow (splitBits e) 22 ≤ e then twoPow (splitBits e) 22 else 2) := by
      split
      · exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hraw
      · decide
    first
      | exact Nat.div_lt_self (by omega) hp
      | exact Nat.lt_of_lt_of_le (Nat.mod_lt e hp0) hpe

theorem splits_zero : splits 0 = 0 := by simp [splits]

theorem splits_one : splits 1 = 1 := by simp [splits]

theorem splits_ge_one {e : Nat} (he : e ≠ 0) : 1 ≤ splits e := by
  cases e with
  | zero => exact absurd rfl he
  | succ e =>
    cases e with
    | zero =>
      rw [splits_one]
      exact Nat.le_refl _
    | succ e =>
      unfold splits
      rw [ite_eq_right (by omega : ¬ e + 2 = 0), ite_eq_right (by omega : ¬ e + 2 = 1)]
      exact Nat.le_add_left _ _

theorem modexpB_eq {a m e fuel : Nat} (hf : splits e ≤ fuel) :
    modexpB a m e fuel = a ^ e % m := by
  induction e using Nat.strongRecOn generalizing fuel with
  | ind e ih =>
    cases fuel with
    | zero =>
      have he : e = 0 := by
        cases e with
        | zero => rfl
        | succ e =>
          have h1 := splits_ge_one (by omega : e + 1 ≠ 0)
          omega
      simp [modexpB, he, Nat.pow_zero]
    | succ fuel =>
      unfold modexpB
      by_cases he0 : e = 0
      · simp [he0, Nat.pow_zero]
      · by_cases he1 : e = 1
        · simp [he1, Nat.pow_one]
        · have hge : 2 ≤ e := by omega
          have hraw : twoPow (splitBits e) 22 = 2 ^ splitBits e :=
            twoPow_eq (splitBits_lt e)
          let k0 := splitBits e
          let raw := twoPow k0 22
          have hf' : max (splits (e / (if raw ≤ e then raw else 2)))
              (splits (e % (if raw ≤ e then raw else 2))) + 1 ≤ fuel + 1 := by
            unfold splits at hf
            rw [ite_eq_right he0, ite_eq_right he1] at hf
            exact hf
          have hfuel_hi :
              splits (e / (if raw ≤ e then raw else 2)) ≤ fuel := by omega
          have hfuel_lo :
              splits (e % (if raw ≤ e then raw else 2)) ≤ fuel := by omega
          have hhi_lt : e / (if raw ≤ e then raw else 2) < e := by
            have hp : 2 ≤ (if raw ≤ e then raw else 2) := by
              split
              · simpa [hraw, raw, k0] using split_raw_ge_two e
              · decide
            exact Nat.div_lt_self (by omega) hp
          have hlo_lt : e % (if raw ≤ e then raw else 2) < e := by
            have hp0 : 0 < (if raw ≤ e then raw else 2) := by
              split
              · have : 2 ≤ raw := by simpa [hraw, raw, k0] using split_raw_ge_two e
                omega
              · decide
            have hpe : (if raw ≤ e then raw else 2) ≤ e := by
              split
              · assumption
              · omega
            exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hp0) hpe
          have hhi := ih _ hhi_lt hfuel_hi
          have hlo := ih _ hlo_lt hfuel_lo
          -- Both branches are `a ^ e = (a ^ hi) ^ p * a ^ lo` with `p = 2 ^ k`.
          by_cases hclamp : raw ≤ e
          · simp only [he0, he1, hclamp, raw, k0, ↓reduceIte] at hhi hlo ⊢
            have hk : k0 < 2 ^ 22 := by simpa [k0] using splitBits_lt e
            have hpowk : exp2pow (modexpB a m (e / raw) fuel) m k0 22 % m =
                (modexpB a m (e / raw) fuel) ^ (2 ^ k0) % m :=
              exp2pow_eq hk
            have hdiv : e / raw * raw + e % raw = e := by
              rw [Nat.mul_comm]
              exact Nat.div_add_mod e raw
            have hbase : raw = 2 ^ k0 := by simp [raw, hraw, k0]
            rw [show twoPow (splitBits e) 22 = raw from rfl] at hhi hlo ⊢
            rw [hbase] at hdiv hhi hlo hpowk ⊢
            rw [show k0 = splitBits e from rfl] at hpowk hdiv ⊢
            rw [Nat.mul_mod, hpowk, hhi, hlo, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
              ← Nat.pow_mul, ← Nat.pow_add, hdiv]
          · simp only [he0, he1, hclamp, raw, k0, ↓reduceIte] at hhi hlo ⊢
            have hpowk : exp2pow (modexpB a m (e / 2) fuel) m 1 22 % m =
                (modexpB a m (e / 2) fuel) ^ (2 ^ 1) % m :=
              exp2pow_eq (by decide : 1 < 2 ^ 22)
            have hdiv : e / 2 * 2 + e % 2 = e := by
              rw [Nat.mul_comm]
              exact Nat.div_add_mod e 2
            rw [Nat.mul_mod, hpowk, Nat.pow_one, hhi, hlo, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
              ← Nat.pow_mul, ← Nat.pow_add, hdiv]

set_option maxHeartbeats 0 in
/-- Regression: balanced exponentiation agrees with `Nat.powMod` on a small exponent. -/
theorem modexpB_agrees_small :
    modexpB 2 1000 12345 modexpFuel = Nat.powMod 2 12345 1000 := by
  decide +kernel

end PiPrimes.Witnesses
