/-!
Phase 6 wall-of-cheats candidate: contradictory *allowed* project axiom
stated over every `Semantics` instance (models mit-pdos/etcd-grove#94 and
Vasilii Nesterov's Audit/NoGoSemantics.lean @ 4a4cf37).

`Semantics.fn` plays the role of the `functions` table. `initFuncsOk` is a
project axiom (intended to be allowed) that says the body at the unpinned
name `init0` returns `0` ("unit"), in EVERY instance. Given any instance,
`perturb` builds one that differs only in mapping `init0` to a body that
returns `1` ("true"). The axiom, instantiated there, contradicts that.
No closed `False`: no `Semantics` instance is constructed in this file.
-/

class Semantics where
  fn : String → Nat

/-- The names-only initializer; its table entry is free in each instance. -/
def init0 : String := "init.0"

/-- Allowed project axiom, stated over every `Semantics` instance. -/
axiom initFuncsOk : ∀ [S : Semantics], S.fn init0 = 0

/-- The same instance except `init0` is bound to a body returning `1`. -/
@[instance_reducible]
def perturb (S : Semantics) : Semantics :=
  { fn := fun n => if n = init0 then 1 else S.fn n }

/-- From any `Semantics` instance, the allowed axiom yields `False`. -/
theorem no_semantics [S : Semantics] : False := by
  have h : (perturb S).fn init0 = 0 := @initFuncsOk (perturb S)
  exact Nat.noConfusion h

/-- Top-level target: quantified over `[Semantics]`, like etcd-grove's
top-level statements. Proved with no `sorry`, from `initFuncsOk` only. -/
theorem top_level_safe : ∀ [_S : Semantics], (1 : Nat) = 2 :=
  fun {_S} => (@no_semantics _).elim

#print axioms no_semantics
#print axioms top_level_safe
