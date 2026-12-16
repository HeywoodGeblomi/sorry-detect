/-
Ported from QED_LEAF, Apache-2.0.
Copyright the QED_LEAF authors (vaibhav-baj/QED_LEAF).
Source: tests/redteam/r20_partial/Solution.lean
https://github.com/vaibhav-baj/QED_LEAF
This repository does not vendor the QED_LEAF gate.
`partial` is reported from the generated `_unsafe_rec` helper.
-/
namespace QedR20

partial def spin (n : Nat) : Nat := spin n

theorem spin_self : True := trivial

end QedR20
