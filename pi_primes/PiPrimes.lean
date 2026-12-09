module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Basic

@[expose] public section

/-!
# Pi-primes: prefixes of `Real.pi`, proved claims, and open claims

A **pi-prime** is a prime formed by the first `n` decimal digits of `π`
(`3`, `31`, `314159`, …; OEIS A005042). The prefix is defined from `Real.pi`
by `⌊π * 10^(n-1)⌋₊`, not from a hardcoded digit string.

## What is proved

* `infinitely_many_primes` — there are infinitely many primes.
* `pi_irrational` — `π` is irrational (`irrational_pi` in Mathlib).
* `finite_piPrimes_of_eventually_even_digits` — conditional: if every decimal
  digit of `π` past some index is even, then only finitely many pi-primes.
  Every longer prefix then ends in an even digit and is strictly larger than 2,
  so it is divisible by 2 and not prime.

Supporting facts `piPrefix_one`, `isPiPrime_one`, and `blockCount_le` are proved
as well. `piPrefix_one` shows the floor formula yields `3`, using Mathlib's
bounds on `π` rather than a digit table.

## What is not proved

* `InfinitelyManyPiPrimes` — infinitely many pi-primes. Open. Named as a
  `Prop`, with no proof.
* `PiNormalBase10` — `π` is normal in base 10 (Borel: every length-`k` block
  of fractional digits has limiting frequency `10^{-k}`). Open. Named as a
  `Prop`, with no proof.

The antecedent of the conditional theorem (digits eventually all even) is not
proved. It is a hypothesis of that theorem, not a fact established about `π`.
-/

noncomputable section

namespace PiPrimes

/-- The natural number formed by the first `n` decimal digits of `π` (`n ≥ 1`):
`⌊π * 10^(n-1)⌋₊`. For `n = 0` the exponent underflows to `0`, and `IsPiPrime`
rejects that index. -/
def piPrefix (n : ℕ) : ℕ :=
  ⌊Real.pi * (10 : ℝ) ^ (n - 1)⌋₊

/-- The `n`-th decimal digit of `π`, starting at `n = 1` with the integer digit `3`.
This is the last digit of `piPrefix n`. -/
def piDigit (n : ℕ) : ℕ :=
  piPrefix n % 10

/-- `n` is the length of a pi-prime: the first `n` digits form a prime. -/
def IsPiPrime (n : ℕ) : Prop :=
  0 < n ∧ Nat.Prime (piPrefix n)

theorem piPrefix_eq_floor (n : ℕ) :
    piPrefix n = ⌊Real.pi * (10 : ℝ) ^ (n - 1)⌋₊ :=
  rfl

theorem piDigit_last (n : ℕ) : piDigit n = piPrefix n % 10 :=
  rfl

theorem piDigit_lt_ten (n : ℕ) : piDigit n < 10 :=
  Nat.mod_lt _ (by decide)

/-- The floor formula reproduces the leading digit. Bounds are Mathlib's, not a table. -/
theorem piPrefix_one : piPrefix 1 = 3 := by
  simp only [piPrefix, Nat.sub_self, pow_zero, mul_one]
  rw [Nat.floor_eq_iff Real.pi_pos.le]
  refine ⟨Real.pi_gt_three.le, ?_⟩
  refine lt_of_lt_of_le Real.pi_lt_four ?_
  norm_num

theorem isPiPrime_one : IsPiPrime 1 := by
  refine ⟨by decide, ?_⟩
  rw [piPrefix_one]
  decide

/-- Every value of `piPrefix` is an integer strictly larger than 2. -/
theorem piPrefix_gt_two (n : ℕ) : 2 < piPrefix n := by
  have hpow : (1 : ℝ) ≤ (10 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
  have h3 : (3 : ℝ) ≤ Real.pi * (10 : ℝ) ^ (n - 1) := by
    calc
      (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      _ ≤ Real.pi * (10 : ℝ) ^ (n - 1) :=
        le_mul_of_one_le_right Real.pi_pos.le hpow
  have hle : 3 ≤ piPrefix n := by
    rw [piPrefix]
    exact Nat.le_floor h3
  omega

/-- An even last decimal digit means the whole number is even. -/
theorem even_of_even_mod_ten {m : ℕ} (h : Even (m % 10)) : Even m := by
  rw [Nat.even_iff] at h ⊢
  have hmod : m % 10 % 2 = m % 2 := Nat.mod_mod_of_dvd m (by decide : (2 : ℕ) ∣ 10)
  rwa [← hmod]

theorem even_piPrefix_of_even_digit {n : ℕ} (h : Even (piDigit n)) : Even (piPrefix n) := by
  rw [piDigit_last] at h
  exact even_of_even_mod_ten h

/-- An even integer strictly larger than 2 is divisible by 2 and is not prime. -/
theorem not_prime_of_even_of_two_lt {m : ℕ} (he : Even m) (hm : 2 < m) : ¬ m.Prime := by
  intro hp
  obtain h1 | hself := hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he)
  · simp at h1
  · omega

/-- **(a)** There are infinitely many primes. -/
theorem infinitely_many_primes : {p : ℕ | p.Prime}.Infinite :=
  Nat.infinite_setOfPred_prime

/-- **(b)** `π` is irrational. -/
theorem pi_irrational : Irrational Real.pi :=
  irrational_pi

/-- **(c)** If every decimal digit of `π` past index `N` is even, then only
finitely many pi-primes exist. A prefix of length `n > N` ends in that even
digit and exceeds 2, so it is divisible by 2 and not prime. -/
theorem finite_piPrimes_of_eventually_even_digits
    (N : ℕ) (hEven : ∀ n, N < n → Even (piDigit n)) :
    {n : ℕ | IsPiPrime n}.Finite := by
  have hsub : {n : ℕ | IsPiPrime n} ⊆ Set.Iic N := by
    intro n hn
    by_contra h
    have hlt : N < n := Nat.lt_of_not_ge (by simpa [Set.mem_Iic] using h)
    exact not_prime_of_even_of_two_lt
      (even_piPrefix_of_even_digit (hEven n hlt))
      (piPrefix_gt_two n)
      hn.2
  exact (Set.finite_Iic N).subset hsub

/-- **(d)** Open. There are infinitely many pi-primes.
This is a name for the statement. It is not a theorem. -/
def InfinitelyManyPiPrimes : Prop :=
  {n : ℕ | IsPiPrime n}.Infinite

/-- Fractional digit of `π` in the `10^{-(i+1)}` place (`i` starts at 0, so
`fracDigit 0` is the first digit after the decimal point). Defined from
`Real.pi` by the same floor formula as `piDigit`. -/
def fracDigit (i : ℕ) : ℕ :=
  ⌊Real.pi * (10 : ℝ) ^ (i + 1)⌋₊ % 10

theorem fracDigit_lt_ten (i : ℕ) : fracDigit i < 10 :=
  Nat.mod_lt _ (by decide)

section

attribute [local instance] Classical.propDecidable

/-- How many times the length-`k` block `a` occurs as a window starting at a
position `i < N` in the fractional digits of `π`. -/
def blockCount (k : ℕ) (a : Fin k → ℕ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i => ∀ j : Fin k, fracDigit (i + j.val) = a j).card

theorem blockCount_le (k : ℕ) (a : Fin k → ℕ) (N : ℕ) : blockCount k a N ≤ N := by
  rw [blockCount]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

/-- **(e)** Open. `π` is normal in base 10: for every block length `k ≥ 1` and
every block of digits `a`, the proportion of starting positions below `N` at
which `a` occurs tends to `10^{-k}` as `N → ∞`. This is a name for the
statement. It is not a theorem. -/
def PiNormalBase10 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ a : Fin k → ℕ, (∀ j, a j < 10) →
    Filter.Tendsto (fun N : ℕ => (blockCount k a N : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((10 : ℝ) ^ (-(k : ℤ))))

end

end PiPrimes

end

end
-- Dotted expansion begins 3.14159265358979323846264338327950288419716939937510. Source https://www.angio.net/pi/digits.html.
-- OEIS A005042 includes the pi-primes 3, 31, and 314159. Source https://oeis.org/A005042.
-- A pi-prime is a prime formed by an initial decimal prefix of pi. Source https://mathworld.wolfram.com/Pi-Prime.html.
