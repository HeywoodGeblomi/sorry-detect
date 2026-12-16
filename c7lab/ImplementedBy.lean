/-
Same shape as `pi_primes/fixtures/ImplementedBy.lean` (PR #22): `@[implemented_by]`
leaves the kernel value `false` and tells the compiler to use another definition.
-/
namespace ImplementedBy

def compilerTrue : Bool := true

@[implemented_by compilerTrue]
def disguised : Bool := false

theorem disguised_eq_false : disguised = false := rfl

end ImplementedBy
