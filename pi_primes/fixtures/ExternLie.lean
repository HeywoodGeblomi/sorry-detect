module

public import Lean

/-!
`@[extern]` replaces the compiled code and does not change the kernel value.
The inline C returns a Lean box for `true`; the kernel definition is `false`.
-/

@[extern c inline "return lean_box(1)"]
def externFlag : Bool := false

theorem externFlag_eq_false : externFlag = false := rfl

theorem externFlag_not_true : externFlag ≠ true := by
  simp [externFlag]

#print axioms externFlag_eq_false
