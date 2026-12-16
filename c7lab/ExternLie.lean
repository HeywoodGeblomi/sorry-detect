/-
Same shape as `pi_primes/fixtures/ExternLie.lean` (PR #22). The inline C would
return a Lean box for `true`. The kernel definition is `false`.
-/
namespace ExternLie

@[extern c inline "return lean_box(1)"]
def externFlag : Bool := false

theorem externFlag_eq_false : externFlag = false := rfl

end ExternLie
