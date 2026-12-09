module

public import Lean

/-!
`@[implemented_by]` changes the compiler's implementation and does not change
the kernel value. `native_decide` is the tactic that trusts the compiler; this
file does not use it. The kernel still reduces `disguised` to `false`.
-/

def compilerTrue : Bool := true

@[implemented_by compilerTrue]
def disguised : Bool := false

theorem disguised_eq_false : disguised = false := rfl

theorem disguised_not_true : disguised ≠ true := by
  simp [disguised]

#print axioms disguised_eq_false
