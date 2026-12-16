/-
A true `@[csimp]` equation, the form that elaborates in
`pi_primes/fixtures/CSimpLie.lean` (PR #22). A false equation does not
elaborate, so it never becomes a replacement.
-/
namespace CSimpLie

def slow : Nat := 0

def fast : Nat := 0

@[csimp] theorem slow_eq_fast : slow = fast := rfl

end CSimpLie
