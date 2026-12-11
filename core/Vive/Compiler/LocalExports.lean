import Std.Data.HashSet
import Vive.Compiler.ExportGroup

namespace Vive.Compiler

open Core (Result embeddedPrefix)

private def sourceGroups : List String → List (List String)
  | [] => [[]]
  | "--from" :: rest => [] :: sourceGroups rest
  | arg :: rest => (sourceGroups rest).modify 0 (arg :: ·)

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
private def localGroup (dir : System.FilePath) (inlineRoots : List String) (withInterface : Bool) :
    List String → IO (Array String × List (Task (Except IO.Error ExportNames)))
  | [] => throw <| IO.userError "expected an input file after export-local or --from"
  | path :: args => do
    let (selection, flags) ← IO.ofExcept (ExportSelection.parse args)
    let group ← ExportGroup.prepare path selection flags withInterface
    IO.FS.createDirAll dir
    let jobs ← group.entries.zipIdx.mapM fun ((proc,symbol),i) => IO.asTask do
      let placement := C.Placement.embedded (inlineRoots.contains symbol)
      let unit ← IO.ofExcept <| (group.emit proc symbol placement).mapError fun msg => s!"{path}: {msg}"
      IO.FS.writeFile (dir / toString i) unit.code
      return group.describe proc unit placement
    return (group.sources, jobs)

private def sharedProviders (units : List ExportNames) (checkName : String → Result Unit) :
    Result (List (String × Core.Native.Provider)) := do
  let frame := units.any (·.frameRuntime)
  let mut known : Std.HashMap String Core.Native.Provider := {}
  let mut ordered := #[]
  for unit in units do
    -- Another unit can introduce runtime.h or link its function definitions.
    let inherited := frame && !unit.frameRuntime
    if inherited then Core.Native.HostABI.checkSymbol unit.symbol true
    for (name,params) in unit.providers do
      checkName name
      if inherited && params != .header && Core.Native.HostABI.runtimeSymbol name true then
        throw s!"foreign C symbol '{name}' is reserved by the native runtime"
      if let some prior := known[name]? then
        unless prior == params do throw s!"foreign C symbol '{name}' has incompatible declarations across exports"
      else
        known := known.insert name params
        ordered := ordered.push (name,params)
  return ordered.toList

/-- The external roots and all their providers share the library's C
    symbol namespace even when emitted into separate translation units. -/
def checkExternalProviders (units : List ExportNames) : Result Unit := do
  if units.length < 2 || !units.any (fun u => u.frameRuntime || !u.providers.isEmpty) then return
  let names := units.foldl (fun (seen : Std.HashSet String) u => seen.insert u.symbol) {}
  discard <| sharedProviders units fun name => do
    if names.contains name then throw s!"foreign C symbol '{name}' conflicts with a public export in this batch"

/-- Several individually admitted roots must also agree on the names and
    provider declarations that share file scope in the host translation unit. -/
def localHeader (units : List ExportNames) (hostPrototypes : Bool) : Result String := do
  let symbols := units.map (·.symbol)
  let names := Std.HashSet.ofList symbols
  unless names.size == symbols.length do throw "local export symbols must be distinct"
  let stems := symbols.map embeddedPrefix
  let ieee := units.any (·.usesIeeeRuntime)
  let providers ← sharedProviders units fun name => do
    if names.contains name || (name.startsWith "vv_local_" && stems.any (name.startsWith ·)) then
      throw s!"foreign C symbol '{name}' conflicts with a local export or its private identifiers"
    if ieee && Core.Native.fpRuntimeSymbol name then
      throw s!"foreign C symbol '{name}' conflicts with the scalar runtime"
  let declaration := if hostPrototypes then Core.Native.foreignTypeCheck else Core.Native.foreignPrototype
  let declarations := providers.map fun (name,params) => declaration name params
  let objects := (units.flatMap (·.providerObjects)).eraseDups
  return String.intercalate "\n" (Core.Native.exportHeader ieee :: objects ++ declarations)

private def localOptions (hostPrototypes : Bool) (roots : List String) (metadata : Option String) :
    List String → Result (Bool × List String × Option String × List String)
  | "--host-prototypes" :: rest => localOptions true roots metadata rest
  | "--inline-root" :: symbol :: rest => localOptions hostPrototypes (symbol :: roots) metadata rest
  | ["--inline-root"] => throw "expected a local export symbol after --inline-root"
  | "--interface" :: file :: rest => localOptions hostPrototypes roots (some file) rest
  | ["--interface"] => throw "expected a file after --interface"
  | rest => pure (hostPrototypes, roots, metadata, rest)

def exportLocal (args : List String) : IO UInt32 := do
  try
    let (hostPrototypes, roots, metadata, args) ← IO.ofExcept (localOptions false [] none args)
    IO.FS.withTempDir fun dir => do
      let mut sources := #[]
      let mut groups := #[]
      try
        for (args,g) in (sourceGroups args).zipIdx do
          let (inputs,jobs) ← localGroup (dir / toString g) roots metadata.isSome args
          sources := sources ++ inputs
          groups := groups.push jobs
      catch err =>
        for batch in groups do for job in batch do discard <| pure job.get
        throw err
      let units ← finishExports groups.toList.flatten
      for symbol in roots do
        unless units.any (·.symbol == symbol) do throw <| IO.userError s!"unknown local export symbol '{symbol}' for --inline-root"
      let header ← IO.ofExcept (localHeader units hostPrototypes)
      writeInterface metadata sources units
      IO.print header
      let sink ← IO.getStdout
      for (batch,g) in groups.toList.zipIdx do
        for i in [:batch.length] do
          sink.putStr "\n"
          copyTo (dir / toString g / toString i) sink
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return 1

end Vive.Compiler
