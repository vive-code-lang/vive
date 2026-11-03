import Vive.Compiler.LoopProfile
import Vive.Compiler.Load
import Vive.Core.Rust

open Vive

private def exporter (file : String) (multipleEntries : Bool) (goal : Core.Loops.Goal) : IO (String → Frontend.Result String) := do
  let program ← Compiler.load file
  let emit := Core.Rust.prepareWithGoal program multipleEntries goal (← Compiler.loopPolicy)
  return fun name => (emit name).mapError fun err => s!"{file}: {err}"

private structure Export where
  source : String
  procedure : String
  output : String
  deriving Inhabited

private def exports : List String → Option (List Export)
  | [] => pure []
  | source :: procedure :: output :: rest => return ⟨source, procedure, output⟩ :: (← exports rest)
  | _ => none

private def exportMany (entries : List Export) (goal : Core.Loops.Goal) : IO Unit := do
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
        let prepared ← exporter entry.source share goal
        pure (prepared, if share then sources.insert entry.source prepared else sources)
    sources := next
    jobs := jobs.push (entry.output, Task.spawn fun _ => emit entry.procedure)
  let units ← jobs.mapM fun (output, job) => do
    return (output, ← IO.ofExcept job.get)
  for (file, code) in units do IO.FS.writeFile file (code ++ "\n")

private def options : List String → Frontend.Result (List String × Core.Loops.Goal)
  | [] => pure ([], .speed)
  | "--goal" :: value :: rest => do
    let some goal := Core.Loops.Goal.parse? value | throw "expected --goal speed or --goal size"
    return (rest,goal)
  | ["--goal"] => throw "expected --goal speed or --goal size"
  | arg :: rest => do
    let (args,goal) ← options rest
    return (arg :: args,goal)

def main (args : List String) : IO UInt32 := do
  try
    let (args,goal) ← IO.ofExcept (options args)
    match args with
    | ["export", file, procedure] =>
      let emit ← exporter file false goal
      IO.println (← IO.ofExcept (emit procedure))
    | "export-many" :: rest =>
      let some (first :: more) := exports rest |
        IO.eprintln "expected FILE PROCEDURE OUTPUT triples"; return (2 : UInt32)
      exportMany (first :: more) goal
    | _ =>
      IO.eprintln "usage: nativeRust export FILE PROCEDURE [--goal speed|size] | nativeRust export-many (FILE PROCEDURE OUTPUT)... [--goal speed|size]"
      return (2 : UInt32)
    return (0 : UInt32)
  catch err => IO.eprintln (toString err); return 1
