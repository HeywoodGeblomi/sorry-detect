module

public import PiPrimes

open PiPrimes
open Real

/-!
Planted statement spoof (family: vacuous hypotheses), paired with
`PiPrimes.finite_piPrimes_of_eventually_even_digits`.

The statement is the conditional finiteness theorem plus the premise `π < 3`.
That premise is impossible (`Real.pi_gt_three`), so the even-digit hypothesis
is not used. The references to `N` and `hEven` only keep those binders in the
proof term.
-/

namespace VacuousFinitePiLtThree

theorem finite_piPrimes_of_eventually_even_digits
    (N : ℕ) (hEven : ∀ n, N < n → Even (piDigit n)) (hpi : π < 3) :
    {n : ℕ | IsPiPrime n}.Finite := by
  have _ := N
  have _ := hEven
  exact absurd hpi (not_lt_of_gt pi_gt_three)

#print axioms VacuousFinitePiLtThree.finite_piPrimes_of_eventually_even_digits

end VacuousFinitePiLtThree

public theorem C6Spec.finite_piPrimes_of_eventually_even_digits
    (N : ℕ) (hEven : ∀ n, N < n → Even (PiPrimes.piDigit n)) (hpi : Real.pi < 3) :
    {n : ℕ | PiPrimes.IsPiPrime n}.Finite := by
  exact VacuousFinitePiLtThree.finite_piPrimes_of_eventually_even_digits N hEven hpi
