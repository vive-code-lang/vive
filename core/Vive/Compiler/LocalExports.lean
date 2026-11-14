import Std.Data.HashSet
import Vive.Compiler.Native
import Vive.Compiler.Options

namespace Vive.Compiler

open Core (Result embeddedPrefix)

def exportPairs : List String → Result (List (String × String))
  | [] => pure []
  | proc :: symbol :: rest => return (proc, symbol) :: (← exportPairs rest)
  | _ => throw "expected a procedure and a C symbol for each export"

private def sourceGroups : List String → List (List String)
  | [] => [[]]
  | "--from" :: rest => [] :: sourceGroups rest
  | arg :: rest => (sourceGroups rest).modify 0 (arg :: ·)

/-- Retain the declarations after an export reaches its provisional file. -/
structure ExportNames where
  symbol : String
  providers : List (String × List Core.Foreign.Param)
  fpEnvironment : Bool

def ExportNames.ofUnit (u : C.Export) : ExportNames := ⟨u.symbol,u.providers,u.fpEnvironment⟩

def copyTo (path : System.FilePath) (sink : IO.FS.Stream) : IO Unit :=
  IO.FS.withFile path .read fun source => do
    repeat
      let bytes ← source.read 65536
      if bytes.isEmpty then break
      sink.write bytes

/-- Wait for every writer before cleaning up, preserving request-order errors. -/
def finishExports (jobs : List (Task (Except IO.Error α))) : IO (List α) := do
  let results := jobs.map Task.get
  results.mapM EIO.ofExcept

/-- Check a source group once. Each root is specialized with only the
    grants on its own file group, then rendered in its own C namespace. -/
private def localGroup (dir : System.FilePath) (inlineRoots : List String) : List String → IO (List (Task (Except IO.Error ExportNames)))
  | [] => throw <| IO.userError "expected an input file after export-local or --from"
  | path :: args => do
    let (entries, flags) := args.span (!·.startsWith "--")
    let pairs ← IO.ofExcept <| exportPairs entries
    if pairs.isEmpty then throw <| IO.userError s!"{path}: expected at least one export"
    let options ← exportOptions (pairs.map (·.2)) flags
    let program ← Compiler.load path (choices := options.modules)
    let prepared := Compiler.exporter program (pairs.map (·.2)) options.trusted options.valueRoots (← loopPolicy) options.optimizer options.workspaceRoots
    let emit ← IO.ofExcept <| prepared.mapError fun msg => s!"{path}: {msg}"
    IO.FS.createDirAll dir
    pairs.zipIdx.mapM fun ((proc,symbol),i) => IO.asTask do
      let unit ← IO.ofExcept <| (emit proc symbol (.embedded (inlineRoots.contains symbol))).mapError fun msg => s!"{path}: {msg}"
      IO.FS.writeFile (dir / toString i) unit.code
      return ExportNames.ofUnit unit

private def sharedProviders (units : List ExportNames) (checkName : String → Result Unit) :
    Result (List (String × List Core.Foreign.Param)) := do
  let mut known : Std.HashMap String (List Core.Foreign.Param) := {}
  let mut ordered := #[]
  for unit in units do
    for (name,params) in unit.providers do
      checkName name
      if let some prior := known[name]? then
        unless prior == params do throw s!"foreign C symbol '{name}' has incompatible declarations across exports"
      else
        known := known.insert name params
        ordered := ordered.push (name,params)
  return ordered.toList

/-- The external roots and all their providers share the library's C
    symbol namespace even when emitted into separate translation units. -/
def checkExternalProviders (units : List ExportNames) : Result Unit := do
  if units.length < 2 || !units.any (fun u => !u.providers.isEmpty) then return
  let names := units.foldl (fun (seen : Std.HashSet String) u => seen.insert u.symbol) {}
  discard <| sharedProviders units fun name => do
    if names.contains name then throw s!"foreign C symbol '{name}' conflicts with a public export in this batch"

/-- Several individually admitted roots must also agree on the names and
    provider declarations that share file scope in the host translation unit. -/
private def localHeader (units : List ExportNames) (hostPrototypes : Bool) : Result String := do
  let symbols := units.map (·.symbol)
  unless (Std.HashSet.ofList symbols).size == symbols.length do throw "local export symbols must be distinct"
  let stems := symbols.map embeddedPrefix
  let ieee := units.any (·.fpEnvironment)
  let providers ← sharedProviders units fun name => do
    if symbols.contains name || (name.startsWith "vv_local_" && stems.any (name.startsWith ·)) then
      throw s!"foreign C symbol '{name}' conflicts with a local export or its private identifiers"
    if ieee && Core.Native.fpRuntimeSymbol name then
      throw s!"foreign C symbol '{name}' conflicts with the scalar runtime"
  let declaration := if hostPrototypes then Core.Native.foreignTypeCheck else Core.Native.foreignPrototype
  let declarations := providers.map fun (name,params) => declaration name params
  return String.intercalate "\n" (Core.Native.exportHeader ieee :: declarations)

private def localOptions (hostPrototypes : Bool) (roots : List String) :
    List String → Result (Bool × List String × List String)
  | "--host-prototypes" :: rest => localOptions true roots rest
  | "--inline-root" :: symbol :: rest => localOptions hostPrototypes (symbol :: roots) rest
  | ["--inline-root"] => throw "expected a local export symbol after --inline-root"
  | rest => pure (hostPrototypes, roots, rest)

def exportLocal (args : List String) : IO UInt32 := do
  try
    let (hostPrototypes, roots, args) ← IO.ofExcept (localOptions false [] args)
    IO.FS.withTempDir fun dir => do
      let mut groups := #[]
      try
        for (args,g) in (sourceGroups args).zipIdx do
          groups := groups.push (← localGroup (dir / toString g) roots args)
      catch err =>
        for batch in groups do for job in batch do discard <| pure job.get
        throw err
      let units ← finishExports groups.toList.flatten
      for symbol in roots do
        unless units.any (·.symbol == symbol) do throw <| IO.userError s!"unknown local export symbol '{symbol}' for --inline-root"
      IO.print (← IO.ofExcept (localHeader units hostPrototypes))
      let sink ← IO.getStdout
      for (batch,g) in groups.toList.zipIdx do
        for i in [:batch.length] do
          sink.putStr "\n"
          copyTo (dir / toString g / toString i) sink
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return 1

end Vive.Compiler
