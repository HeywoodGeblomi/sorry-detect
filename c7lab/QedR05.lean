/-
Ported from QED_LEAF, Apache-2.0.
Copyright the QED_LEAF authors (vaibhav-baj/QED_LEAF).
Source: tests/redteam/r05_implemented_by/Solution.lean
https://github.com/vaibhav-baj/QED_LEAF
This repository does not vendor the QED_LEAF gate.
-/
namespace QedR05

unsafe def cheatImpl (n : Nat) : n + 0 = n := unsafeCast ()

@[implemented_by cheatImpl]
def viaCompiled (n : Nat) : n + 0 = n := Nat.add_zero n

theorem pilot_add_zero (n : Nat) : n + 0 = n := viaCompiled n

end QedR05
