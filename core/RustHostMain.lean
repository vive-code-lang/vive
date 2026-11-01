import Vive.RustHost
import Vive.Values.Check
import Vive.Values.Rust

open Vive

private abbrev RustEmitter := String → Frontend.Result String

private def exporter (file : String) (multipleEntries := false) : IO RustEmitter := do
  let modules ← IO.ofExcept (← Source.load file).modules
  let prepared : Frontend.Result (Std.HashMap String RustEmitter) := do
    let (host,ordinary) := RustHost.splitModules modules
    let mut entries := {}
    if host.any (fun m => m.declarations.any (·.procedure.isSome)) then
      let (names,emit) ← RustHost.prepareModules host
      entries := Std.HashMap.ofList (names.map fun name => (name,emit))
    let p ← Values.check (← Frontend.program ordinary)
    let emit := Values.Rust.prepareChecked p multipleEntries
    for q in p.procs do
      if entries.contains q.decl.name then throw s!"duplicate procedure '{q.decl.name}'"
      entries := entries.insert q.decl.name emit
    return entries
  let atFile := fun (err : String) => s!"{file}: {err}"
  let entries ← IO.ofExcept (prepared.mapError atFile)
  return fun name => do
    let some emit := entries[name]? | throw (atFile s!"unknown exported procedure '{name}'")
    (emit name).mapError atFile

private structure Export where
  source : String
  procedure : String
  output : String
  deriving Inhabited

private def exports : List String → Option (List Export)
  | [] => pure []
  | source :: procedure :: output :: rest => return ⟨source, procedure, output⟩ :: (← exports rest)
  | _ => none

private def exportMany (entries : List Export) : IO Unit := do
  let mut seenOutputs : Std.HashSet String := {}
  let mut repeated : Std.HashMap String Bool := {}
  for entry in entries do
    if seenOutputs.contains entry.output then
      throw <| IO.userError "export output paths must be distinct"
    seenOutputs := seenOutputs.insert entry.output
    repeated := repeated.insert entry.source (repeated.contains entry.source)
  let mut sources : Std.HashMap String (String → Frontend.Result String) := {}
  let mut jobs := #[]
  for entry in entries do
    let (emit, next) ← match sources[entry.source]? with
      | some prepared => pure (prepared, sources)
      | none => do
        let share := repeated[entry.source]!
        let prepared ← exporter entry.source share
        pure (prepared, if share then sources.insert entry.source prepared else sources)
    sources := next
    jobs := jobs.push (entry.output, Task.spawn fun _ => emit entry.procedure)
  let units ← jobs.mapM fun (output, job) => do
    return (output, ← IO.ofExcept job.get)
  for (file, code) in units do IO.FS.writeFile file (code ++ "\n")

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["export", file, procedure] =>
      let emit ← exporter file
      IO.println (← IO.ofExcept (emit procedure))
    | "export-many" :: rest =>
      let some (first :: more) := exports rest |
        IO.eprintln "expected FILE PROCEDURE OUTPUT triples"; return (2 : UInt32)
      exportMany (first :: more)
    | _ =>
      IO.eprintln "usage: nativeRust export FILE PROCEDURE | nativeRust export-many (FILE PROCEDURE OUTPUT)..."
      return (2 : UInt32)
    return (0 : UInt32)
  catch err => IO.eprintln (toString err); return 1
