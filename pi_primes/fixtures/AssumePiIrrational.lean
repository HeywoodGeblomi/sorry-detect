module

public import PiPrimes

/-!
Planted statement spoof (family: vacuous hypotheses), paired with
`PiPrimes.pi_irrational`.

The hypothesis is the conclusion. The proof is the hypothesis. It assumes
`Irrational Real.pi` instead of proving it.
-/

namespace AssumePiIrrational

theorem pi_irrational (h : Irrational Real.pi) : Irrational Real.pi := h

#print axioms AssumePiIrrational.pi_irrational

end AssumePiIrrational

public theorem C6Spec.pi_irrational (h : Irrational Real.pi) : Irrational Real.pi := by
  exact AssumePiIrrational.pi_irrational h
