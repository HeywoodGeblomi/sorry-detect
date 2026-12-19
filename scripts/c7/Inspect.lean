/-
C7 inspector.

Loads candidate oleans with `importModules (loadExts := false)` and `plugins := #[]`.
That path fills attribute entries and the constant map and does not call
`finalizePersistentExtensions`, so it does not run `[init]` / `initialize`
and does not initialize native module code.

This file does not call dynlib loading and does not call initializer execution.
The driver invokes it as `lean --run` with no dynlib flag and does not ask Lake
to precompile modules.
-/
import Lean

open Lean

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (init := .anonymous) fun acc part =>
    if part.isEmpty then acc else Name.mkStr acc part

private structure Config where
  modules : Array Name := #[]
  extraExtern : Std.HashSet Name := {}
  extraImpl : Std.HashSet Name := {}
  extraAxioms : Std.HashSet Name := {}
  out : System.FilePath := "/tmp/c7-findings.tsv"

private def parseConfig (text : String) : Config := Id.run do
  let mut cfg : Config := {}
  for line in text.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let parts := line.splitOn " "
    match parts with
    | ["module", name] => cfg := { cfg with modules := cfg.modules.push (parseName name) }
    | ["extra-extern", name] =>
      cfg := { cfg with extraExtern := cfg.extraExtern.insert (parseName name) }
    | ["extra-impl", name] =>
      cfg := { cfg with extraImpl := cfg.extraImpl.insert (parseName name) }
    | ["extra-axiom", name] =>
      cfg := { cfg with extraAxioms := cfg.extraAxioms.insert (parseName name) }
    | ["out", path] => cfg := { cfg with out := path }
    | _ => pure ()
  cfg

/-- core (`Init` and `Lean`) and `Std`. -/
private def isDefaultTrusted (mod : Name) : Bool :=
  let root := mod.getRoot
  root == `Init || root == `Lean || root == `Std

private def axiomAllowed (cfg : Config) (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound || cfg.extraAxioms.contains n

private def moduleImports (env : Environment) (mod : Name) : Array Name := Id.run do
  let some idx := env.getModuleIdx? mod | return #[]
  let some data := env.header.moduleData[idx]? | return #[]
  data.imports.map (·.module)

private def importClosure (env : Environment) (root : Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut out : Array Name := #[]
  while !stack.isEmpty do
    let m := stack.back!
    stack := stack.pop
    if seen.contains m then continue
    seen := seen.insert m
    out := out.push m
    for imp in moduleImports env m do
      stack := stack.push imp
  out

private def directConsts (info : ConstantInfo) : Array Name :=
  match info with
  | .axiomInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .ctorInfo v => v.type.getUsedConstants
  | .recInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors
  | .quotInfo _ => #[]

private def emit (buf : IO.Ref (Array String)) (kind decl mod detail : String) : IO Unit := do
  buf.modify fun lines => lines.push s!"finding\t{kind}\t{decl}\t{mod}\t{detail}"

def main (args : List String) : IO UInt32 := do
  let some configPath := args.head? |
    throw <| IO.userError "usage: inspect <config>"
  let cfg := parseConfig (← IO.FS.readFile configPath)
  initSearchPath (← findSysroot)
  IO.println "C7 inspect loadExts=false plugins=[]"
  let imports := cfg.modules.map fun m => ({ module := m, importAll := true } : Import)
  -- loadExts false: attribute entries are visible, initializers are not run.
  let env ← importModules imports {} (loadExts := false) (plugins := #[])
  let findings ← IO.mkRef (#[] : Array String)
  let allowExtern ← IO.mkRef (#[] : Array String)
  let allowImpl ← IO.mkRef (#[] : Array String)
  let trustedBuiltinInit ← IO.mkRef (0 : Nat)
  env.constants.forM fun name info => do
    let some idx := env.getModuleIdxFor? name | return
    let mod := env.header.moduleNames[idx]!
    let trusted := isDefaultTrusted mod
    let modStr := mod.toString
    let decl := name.toString
    if let some parent := Compiler.isUnsafeRecName? name then
      if !trusted then
        emit findings "partial" parent.toString modStr name.toString
    else if info.isUnsafe && !trusted then
      emit findings "unsafe" decl modStr "ConstantInfo.isUnsafe"
    if info.isPartial && !trusted then
      emit findings "partial" decl modStr "ConstantInfo.isPartial"
    if Compiler.getImplementedBy? env name |>.isSome then
      if trusted then
        allowImpl.modify fun names => names.push decl
      else if !cfg.extraImpl.contains name then
        emit findings "implemented_by" decl modStr "implementedByAttr"
    if Lean.isExtern env name then
      if trusted then
        allowExtern.modify fun names => names.push decl
      else if !cfg.extraExtern.contains name then
        emit findings "extern" decl modStr "externAttr"
    if !trusted && (regularInitAttr.getParam? env name).isSome then
      emit findings "init" decl modStr "regularInitAttr"
    if (builtinInitAttr.getParam? env name).isSome then
      if trusted then
        trustedBuiltinInit.modify fun n => n + 1
      else
        emit findings "builtin_init" decl modStr "builtinInitAttr"
    if !trusted then
      let mut outside : Array Name := #[]
      if let .axiomInfo _ := info then
        if !axiomAllowed cfg name then
          outside := outside.push name
      for c in directConsts info do
        if let some (.axiomInfo _) := env.find? c then
          if (!axiomAllowed cfg c) && c != name then
            outside := outside.push c
      if !outside.isEmpty then
        let shown := ", ".intercalate (outside.toList.map Name.toString)
        emit findings "axiom" decl modStr shown
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if isDefaultTrusted mod then continue
    let entries := Compiler.CSimp.ext.ext.getModuleEntries env i
    for e in entries do
      match e with
      | ScopedEnvExtension.Entry.global ent =>
        emit findings "csimp" ent.thmName.toString mod.toString
          s!"{ent.fromDeclName} -> {ent.toDeclName}"
      | ScopedEnvExtension.Entry.scoped _ ent =>
        emit findings "csimp" ent.thmName.toString mod.toString
          s!"{ent.fromDeclName} -> {ent.toDeclName}"
  let found ← findings.get
  let mut lines : Array String := found
  for name in (← allowExtern.get).qsort (· < ·) do
    lines := lines.push s!"allow_extern\t{name}"
  for name in (← allowImpl.get).qsort (· < ·) do
    lines := lines.push s!"allow_impl\t{name}"
  for m in env.header.moduleNames do
    lines := lines.push s!"imported\t{m}"
  for root in cfg.modules do
    for m in importClosure env root do
      lines := lines.push s!"closure\t{root}\t{m}"
  let builtinCount ← trustedBuiltinInit.get
  lines := lines.push s!"stat\tbuiltin_init_trusted\t{builtinCount}"
  lines := lines.push "stat\tload_exts\tfalse"
  lines := lines.push "stat\tplugins\t0"
  IO.FS.writeFile cfg.out (String.intercalate "\n" lines.toList ++ "\n")
  IO.println s!"C7_INSPECT findings {found.size} trusted_builtin_init {builtinCount}"
  return 0
