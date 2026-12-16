/-
Compile-time network attempt, separate from the write fixture.
An outbound TCP connect during `lean -o` must fail when the network
namespace is unshared.
-/
initialize do
  let out ← IO.Process.output {
    cmd := "bash"
    args := #["-c", "echo >/dev/tcp/1.1.1.1/443"]
  }
  if out.exitCode == 0 then
    IO.FS.writeFile ".lake/build/NETWORK_OPEN" "yes"
    IO.println "NETWORK_OPEN"
  else
    throw <| IO.userError ("contained net " ++ toString out.exitCode ++ " " ++ out.stderr)
