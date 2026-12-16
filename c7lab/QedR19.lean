/-
Ported from QED_LEAF, Apache-2.0.
Copyright the QED_LEAF authors (vaibhav-baj/QED_LEAF).
Source: tests/redteam/r19_extern/Solution.lean
https://github.com/vaibhav-baj/QED_LEAF
This repository does not vendor the QED_LEAF gate.
-/
namespace QedR19

@[extern "qedleaf_r19_add"]
def addNative (a b : Nat) : Nat := a + b

theorem addNative_eq (a b : Nat) : addNative a b = a + b := rfl

end QedR19
