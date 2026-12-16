/-
Same shape as `pi_primes/fixtures/InitializeEnv.lean` (PR #22): `initialize` and
`@[init]`. The log line is so a later inspection can show it did not run again.
-/
namespace InitializeEnv

initialize do
  IO.FS.withFile ".lake/build/c7-init-ran.log" .append fun h => h.putStrLn "initialize"

@[init] def initAttrProbe : IO Unit := do
  IO.FS.withFile ".lake/build/c7-init-ran.log" .append fun h => h.putStrLn "init-attr"

theorem init_adds_nothing : True := trivial

end InitializeEnv
