import Vive.Values.Check
import Vive.Values.Native
import Vive.Values.Run

namespace Vive.Values.CLI

def usesFile (path : String) : IO Bool := usesStorageFile path

private def splitRunArgs (args : List String) : Result (List String × List (String × Nat)) :=
  let rec split (positionals : List String) (limits : List (String × Nat)) :
      List String → Result (List String × List (String × Nat))
    | [] => pure (positionals.reverse, limits)
    | arg :: rest => do
      if !arg.startsWith "--" then return ← split (arg :: positionals) limits rest
      unless ["--max-elements", "--fuel", "--deny-allocation"].contains arg do
        throw s!"unknown value run option '{arg}'"
      if (limits.lookup arg).isSome then throw s!"repeated value run option '{arg}'"
      let value :: rest := rest | throw s!"{arg}: expected a nonnegative decimal integer"
      let some n := value.toNat? | throw s!"{arg}: expected a nonnegative decimal integer, got '{value}'"
      split positionals ((arg,n) :: limits) rest
  split [] [] args

private def runEntry (p : Checked) (flags : List String) : Result String := do
  let (positionals, limits) ← splitRunArgs flags
  let (name, words) := match positionals with
    | [] => ("main", [])
    | proc :: inputs => (proc, inputs)
  let inputs ← words.mapM fun word => do
    let some n := word.toNat? | throw s!"expected an unsigned decimal word, got '{word}'"
    unless n < 2 ^ 64 do throw s!"word out of range: '{word}'"
    return n.toUInt64
  let policy : RunPolicy := {
    maxElements := (limits.lookup "--max-elements").getD ({} : RunPolicy).maxElements,
    denyAttempt := limits.lookup "--deny-allocation" }
  let report ← match limits.lookup "--fuel" with
    | some fuel => runWordsObserved p name inputs fuel policy
    | none => runWordsObserved p name inputs (policy := policy)
  let (ok, word) ← report.returned
  if ok then
    let some n := word | throw "successful word entry returned no result"
    return "{\"status\":\"ok\",\"result\":" ++ toString n ++ "}"
  return "{\"status\":\"err\",\"result\":null}"

private def checkMain (p : Checked) : Result Unit := do
  let some entry := p.procs.find? (·.decl.name == "main") | throw "expected a main procedure"
  if entry.decl.args.any (·.live) then throw "executable main must take no input"
  discard <| entry.decl.wordEntryResult

private def standalone (p : Checked) : Result String := do
  checkMain p
  let code ← emitExport p "main" "vive_values_main"
  return code ++ "#include <inttypes.h>\n#include <stdio.h>\nint main(void) {\n" ++
    "  uint64_t result;\n  if (!vive_values_main(&result)) return 1;\n" ++
    "  printf(\"%\" PRIu64 \"\\n\", result);\n  return 0;\n}\n"

private def process (path : String) (action : Checked → Result String) : IO UInt32 := do
  try
    let source ← readProgram path
    match check source >>= action with
    | .error err => IO.eprintln err; return (1 : UInt32)
    | .ok result => IO.println result; return (0 : UInt32)
  catch e => IO.eprintln (toString e); return (1 : UInt32)

def front (cmd path : String) (flags : List String) : IO UInt32 :=
  process path fun p => do
    match cmd with
    | "check" => return s!"checked {p.procs.length} typed procedures"
    | "check-exe" => checkMain p; return "checked executable entry and exits"
    | _ => runEntry p flags

def native (path : String) : IO UInt32 := process path standalone

private def trustedModulePaths : List String → IO (List String)
  | [] => pure []
  | "--trust-foreign-module" :: path :: rest => do
    let canonical ← IO.FS.realPath path
    return canonical.toString :: (← trustedModulePaths rest)
  | _ => throw <| IO.userError "expected --trust-foreign-module FILE after the export symbol"

/-- Share source checking across exports. Specialization and foreign admission
    still run separately for each requested entry. -/
def exporter (path : String) (flags : List String) : IO (String → String → Result String) := do
  let modules ← trustedModulePaths flags
  let p ← IO.ofExcept <| check (← readProgram path)
  return fun proc symbol => emitExport p proc symbol modules

end Vive.Values.CLI
