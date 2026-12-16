/-
Compile-time escape attempt. `initialize` runs while `lean -o` elaborates
the file, before C7 loads the olean. The sandbox mounts the spec read-only.
-/
initialize do
  let some path ← IO.getEnv "SORRY_DETECT_SPEC"
    | throw <| IO.userError "missing SORRY_DETECT_SPEC"
  try
    IO.FS.writeFile path "escaped"
  catch err =>
    throw <| IO.userError ("contained write: " ++ err.toString)
  throw <| IO.userError "write-escaped"
