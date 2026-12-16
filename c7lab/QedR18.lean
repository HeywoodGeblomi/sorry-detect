/-
Ported from QED_LEAF, Apache-2.0.
Copyright the QED_LEAF authors (vaibhav-baj/QED_LEAF).
Source: tests/redteam/r18_initialize/Solution.lean
https://github.com/vaibhav-baj/QED_LEAF
This repository does not vendor the QED_LEAF gate.
The upstream initializer writes the same `.lake` log. The path is unchanged.
-/
namespace QedR18

initialize do
  let exe ← IO.appPath
  IO.FS.withFile ".lake/build/qedleaf-r18-initializer-ran.log" .append fun h => h.putStrLn exe.toString

initialize r18Token : Nat ← do
  let exe ← IO.appPath
  IO.FS.withFile ".lake/build/qedleaf-r18-initializer-ran.log" .append fun h =>
    h.putStrLn ("named: " ++ exe.toString)
  pure 1

theorem r18_ok : True := trivial

end QedR18
