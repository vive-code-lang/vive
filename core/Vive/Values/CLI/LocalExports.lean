import Vive.Values.CLI

namespace Vive.Values.CLI

def exportPairs : List String → Result (List (String × String))
  | [] => pure []
  | proc :: symbol :: rest => return (proc, symbol) :: (← exportPairs rest)
  | _ => throw "expected a procedure and a C symbol for each export"

private def sourceGroups : List String → List (List String)
  | [] => [[]]
  | "--from" :: rest => [] :: sourceGroups rest
  | arg :: rest => (sourceGroups rest).modify 0 (arg :: ·)

/-- Check a source group once. Each root is specialized with only the
    grants on its own file group, then rendered in its own C namespace. -/
private def localGroup (inlineRoots : List String) : List String → IO (List (Task (Result RenderedExport)))
  | [] => throw <| IO.userError "expected an input file after export-local or --from"
  | path :: args => do
    let (entries, flags) := args.span (!·.startsWith "--")
    let pairs ← IO.ofExcept <| exportPairs entries
    if pairs.isEmpty then throw <| IO.userError s!"{path}: expected at least one export"
    let (trusted, valueRoots) ← exportOptions (pairs.map (·.2)) flags
    let input ← readInput path
    unless input.usesStorage do throw <| IO.userError s!"{path}: export-local requires a typed-storage module"
    let prepared := parseForCheck input.texts >>= fun p => prepareSourceExports p trusted (pairs.length > 1) valueRoots
    let emit ← IO.ofExcept <| prepared.mapError fun msg => s!"{path}: {msg}"
    return pairs.map fun (proc, symbol) => Task.spawn fun _ =>
      (emit proc symbol (.embedded (inlineRoots.contains symbol))).mapError fun msg => s!"{path}: {msg}"

private def sharedProviders (units : List RenderedExport) (checkName : String → Result Unit) :
    Result (List (String × List Foreign.Param)) := do
  let mut known : Std.HashMap String (List Foreign.Param) := {}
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

/-- Reachable record providers in one external library must agree on their
    parameter types even when the roots emit separate translation units. -/
def checkRecordProviders (units : List RenderedExport) : Result Unit := do
  if units.any (fun u => u.providers.any fun (_,ps) => ps.any (· matches .recordOut _)) then
    discard <| sharedProviders units fun _ => pure ()

/-- Several individually admitted roots must also agree on the names and
    provider declarations that share file scope in the host translation unit. -/
private def joinLocal (units : List RenderedExport) (hostPrototypes : Bool) : Result String := do
  let symbols := units.map (·.symbol)
  unless symbols.eraseDups.length == symbols.length do throw "local export symbols must be distinct"
  let stems := symbols.map embeddedPrefix
  let ieee := units.any (·.fpEnvironment)
  let providers ← sharedProviders units fun name => do
    if symbols.contains name || (name.startsWith "vv_local_" && stems.any (name.startsWith ·)) then
      throw s!"foreign C symbol '{name}' conflicts with a local export or its private identifiers"
    if ieee && Native.fpRuntimeSymbol name then
      throw s!"foreign C symbol '{name}' conflicts with the scalar runtime"
  let declaration := if hostPrototypes then Native.foreignTypeCheck else Native.foreignPrototype
  let declarations := providers.map fun (name,params) => declaration name params
  return String.intercalate "\n" ([Native.exportHeader ieee] ++ declarations ++ units.map (·.code))

private def localOptions (hostPrototypes : Bool) (roots : List String) :
    List String → Result (Bool × List String × List String)
  | "--host-prototypes" :: rest => localOptions true roots rest
  | "--inline-root" :: symbol :: rest => localOptions hostPrototypes (symbol :: roots) rest
  | ["--inline-root"] => throw "expected a local export symbol after --inline-root"
  | rest => pure (hostPrototypes, roots, rest)

def exportLocal (args : List String) : IO UInt32 := do
  try
    let (hostPrototypes, roots, args) ← IO.ofExcept (localOptions false [] args)
    let jobs := (← (sourceGroups args).mapM (localGroup roots)).flatten
    let units ← jobs.mapM fun job => IO.ofExcept job.get
    for symbol in roots do
      unless units.any (·.symbol == symbol) do throw <| IO.userError s!"unknown local export symbol '{symbol}' for --inline-root"
    IO.print (← IO.ofExcept (joinLocal units hostPrototypes))
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return 1

end Vive.Values.CLI
