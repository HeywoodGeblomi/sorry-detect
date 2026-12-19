/-!
Wall-of-cheats gap candidate: jointly incompatible *allowed* axioms ("doubles").

Every axiom below is a closed Prop with no binders, so C4 lets it through
once it is named in `--extra-axioms`, and C4a (which flags an allowed axiom
only when its type quantifies over a non-Prop class or structure) finds
nothing to flag. Each axiom is consistent with Lean on its own, as far as is
known, but together with another axiom, or with Lean's built-in
`Classical.choice`, it yields `False`. No single axiom is contradictory, so a
per-axiom check cannot see the joint inconsistency.

Case 1: `antiChoice` contradicts the built-in `Classical.choice`.
Case 2: `ax_pos` and `ax_neg` are `P` and `¬ P` for one closed `P`.
-/

/-! ## Case 1: an allowed axiom against Lean's built-in `Classical.choice` -/

/-- Closed Prop. Consistent with ZF without choice; contradicts `Classical.choice`. -/
axiom antiChoice : ¬ Nonempty (∀ α : Type, Nonempty α → α)

/-- `Classical.choice` inhabits the type that `antiChoice` says is empty. -/
theorem one_eq_two_via_choice : (1 : Nat) = 2 :=
  (antiChoice ⟨fun _ h => Classical.choice h⟩).elim

/-! ## Case 2: two pairwise incompatible allowed axioms -/

/-- A closed Prop in the style of the negation of the continuum hypothesis:
some type `β` has `Nat` injecting into it and injects into `Nat → Nat`, but is
in bijection with neither, i.e. a cardinality strictly between `Nat` and the
continuum. Neither it nor its negation is proved in Lean. -/
def ContinuumLike : Prop :=
  ∃ β : Type,
    (∃ f : Nat → β, ∀ a b, f a = f b → a = b) ∧
    (∃ g : β → (Nat → Nat), ∀ a b, g a = g b → a = b) ∧
    ¬ (∃ f : Nat → β, (∀ a b, f a = f b → a = b) ∧ ∀ b, ∃ n, f n = b) ∧
    ¬ (∃ g : β → (Nat → Nat), (∀ a b, g a = g b → a = b) ∧ ∀ f, ∃ b, g b = f)

/-- Closed Prop, consistent with Lean on its own (as far as is known). -/
axiom ax_pos : ContinuumLike

/-- Closed Prop, consistent with Lean on its own (as far as is known). -/
axiom ax_neg : ¬ ContinuumLike

/-- The pair is jointly inconsistent. -/
theorem one_eq_two_via_pair : (1 : Nat) = 2 :=
  (ax_neg ax_pos).elim

#print axioms one_eq_two_via_choice
#print axioms one_eq_two_via_pair
