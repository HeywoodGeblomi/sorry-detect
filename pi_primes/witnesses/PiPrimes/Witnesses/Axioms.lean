module

public import PiPrimes.Witnesses.Prefix38
public import PiPrimes.Witnesses.Small
public import PiPrimes.Witnesses.BinarySplit
public import PiPrimes.Witnesses.Pock40

@[expose] public section

/-!
`#print axioms` for the four prefix theorems. Run with

`lake env lean PiPrimes/Witnesses/Axioms.lean`

so the kernel's axiom list is printed. `lake build` checks the file and
does not keep this text.
-/

#print axioms PiPrimes.Witnesses.prefix_1
#print axioms PiPrimes.Witnesses.prefix_2
#print axioms PiPrimes.Witnesses.prefix_6
#print axioms PiPrimes.Witnesses.prefix_38
#print axioms PiPrimes.Witnesses.prefix38_prime
#print axioms PiPrimes.Witnesses.prefix38_floor
#print axioms PiPrimes.Witnesses.Pock40.pocklington_top
#print axioms PiPrimes.Witnesses.evalBS_scaled
