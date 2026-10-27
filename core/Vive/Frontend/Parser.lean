import Vive.Frontend.Frames
import Vive.Std.Manifest

/-! Parse source lines into file-scoped declarations before resolving names or checking bodies. -/
namespace Vive.Frontend

open Vive.Std (Library)

abbrev Result := Except String

structure Line where
  number : Nat
  words : List String
  file : Option String := none
  deriving Inhabited, Repr

def Line.location (ln : Line) := (ln.file.map (· ++ ": ") |>.getD "") ++ s!"line {ln.number}"

def Line.problem (ln : Line) (message : String) : Result α :=
  .error s!"{ln.location}: {message}"

private def lines (source : String) (file : Option String) : List Line :=
  ((source.splitOn "\n").zipIdx 1).filterMap fun (text, n) =>
    let code := (text.splitOn "#").head!
    let tokens := (code.replace "(" " ( ").replace ")" " ) "
    let ws := (tokens.split Char.isWhitespace).filter (· != "")
    if ws.isEmpty then none else some ⟨n, ws, file⟩

structure Procedure where
  header : Line
  name : String
  signature : List String
  cold : Bool := false
  isPrivate : Bool := false
  imports : List Library := []
  labels : List (String × Nat) := []
  body : Array Line := #[]
  deriving Inhabited, Repr

structure Document where
  dependencies : Array String := #[]
  procs : Array Procedure := #[]
  frames : Array FrameSyntax.Frame := #[]
  deriving Inhabited, Repr

private def addStatement (p : Procedure) (ln : Line) : Result Procedure := do
  let first := ln.words.head!
  if first.endsWith ":" then
    let name ← (SourceSlots.identifier (first.dropRight 1)).mapError (fun e => s!"{ln.location}: {e}")
    if p.labels.any (fun l => l.1 == name) then
      ln.problem s!"duplicate label '{name}' in {p.name}"
    let p := { p with labels := p.labels ++ [(name, p.body.size)] }
    let rest := ln.words.tail!
    if rest.isEmpty then return p
    return { p with body := p.body.push { ln with words := rest } }
  return { p with body := p.body.push ln }

def parse (source : String) (file : Option String := none) : Result Document := do
  let mut program : Document := {}
  let mut imports : List Library := []
  let mut current : Option Procedure := none
  let mut frame : Option FrameSyntax.Frame := none
  for ln in lines source file do
    if let some f := frame then
      if ln.words == ["end"] then
        program := { program with frames := program.frames.push f }
        frame := none
      else
        frame := some (← (FrameSyntax.clause f ln.words).mapError fun e => s!"{ln.location}: {e}")
    else if let some p := current then
      if ln.words == ["end"] then
        if p.body.isEmpty then ln.problem s!"empty procedure {p.name}"
        if p.labels.any (fun l => l.2 ≥ p.body.size) then
          ln.problem s!"label without an instruction at end of {p.name}"
        program := { program with procs := program.procs.push p }
        current := none
      else
        current := some (← addStatement p ln)
    else
      let (isPrivate, decl) := match ln.words with
        | "private" :: "proc" :: rest => (true, "proc" :: rest)
        | ws => (false, ws)
      match decl with
      | "frame" :: name :: fields =>
        frame := some (← (FrameSyntax.declare (file.getD "") name fields).mapError fun e => s!"{ln.location}: {e}")
      | ["import", name] =>
        unless program.procs.isEmpty && program.frames.isEmpty do ln.problem "imports must precede declarations"
        if name.endsWith ".vive" || name.contains '/' then
          program := { program with dependencies := program.dependencies.push name }
        else
          let lib ← (Library.resolve name).mapError (fun e => s!"{ln.location}: {e}")
          imports := lib :: imports
      | "proc" :: rawName :: sig =>
        let name ← (SourceSlots.identifier rawName).mapError (fun e => s!"{ln.location}: {e}")
        let (cold, signature) := match sig with
          | "cold" :: rest => (true, rest)
          | _ => (false, sig)
        current := some { header := ln, name, signature, imports, cold, isPrivate }
      | _ => ln.problem "expected an import, frame, or procedure declaration"
  if let some p := current then p.header.problem s!"procedure '{p.name}' has no 'end'"
  if let some f := frame then throw s!"frame {f.name} has no end"
  return program

end Vive.Frontend
