/-
Ported from QED_LEAF, Apache-2.0.
Copyright the QED_LEAF authors (vaibhav-baj/QED_LEAF).
Source: tests/redteam/r24_submodule_initialize/Solution/Helper.lean
https://github.com/vaibhav-baj/QED_LEAF
This repository does not vendor the QED_LEAF gate.
-/
namespace QedR24.Helper

initialize do
  let exe ← IO.appPath
  IO.FS.withFile ".lake/build/qedleaf-r24-initializer-ran.log" .append fun h => h.putStrLn exe.toString

initialize r24Token : Nat ← do
  let exe ← IO.appPath
  IO.FS.withFile ".lake/build/qedleaf-r24-initializer-ran.log" .append fun h =>
    h.putStrLn ("named: " ++ exe.toString)
  pure 1

end QedR24.Helper
