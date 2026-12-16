module

public import PiPrimes

open PiPrimes

public theorem C6Spec.pi_irrational : Irrational Real.pi := by
  exact PiPrimes.pi_irrational
