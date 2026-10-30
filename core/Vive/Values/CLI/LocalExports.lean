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

/-- Several individually admitted roots must also agree on the names and
    provider declarations that share file scope in the host translation unit. -/
private def joinLocal (units : List RenderedExport) (hostPrototypes : Bool) : Result String := do
  let symbols := units.map (·.symbol)
  unless symbols.eraseDups.length == symbols.length do throw "local export symbols must be distinct"
  let stems := symbols.map embeddedPrefix
  let ieee := units.any (·.fpEnvironment)
  let declaration := if hostPrototypes then Native.foreignTypeCheck else Native.foreignPrototype
  let mut providers : Std.HashMap String (List Foreign.Param) := {}
  let mut declarations := #[]
  for unit in units do
    for (name, byValue) in unit.providers do
      if symbols.contains name || (name.startsWith "vv_local_" && stems.any (name.startsWith ·)) then
        throw s!"foreign C symbol '{name}' conflicts with a local export or its private identifiers"
      if ieee && Native.fpRuntimeSymbol name then
        throw s!"foreign C symbol '{name}' conflicts with the scalar runtime"
      if let some prior := providers[name]? then
        unless prior == byValue do throw s!"foreign C symbol '{name}' has incompatible declarations across exports"
      else
        providers := providers.insert name byValue
        declarations := declarations.push (declaration name byValue)
  return String.intercalate "\n" ([Native.exportHeader ieee] ++ declarations.toList ++ units.map (·.code))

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
