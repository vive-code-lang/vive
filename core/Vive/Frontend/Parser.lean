import Vive.Source.Module
import Vive.Frontend.Frames
import Vive.Std.Manifest

/-! Parse source lines into file-scoped declarations before resolving names or checking bodies. -/
namespace Vive.Frontend

open Vive.Std (Library)

abbrev Result := Except String

abbrev Line := Source.Line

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

def parseModule (module : Source.Module) : Result Document := do
  let mut program : Document := {}
  let mut imports : List Library := []
  for d in module.declarations do
    let ln := d.header
    match d.words with
    | "frame" :: name :: fields =>
      if d.isPrivate then ln.problem "expected an import, frame, or procedure declaration"
      let frame ← (FrameSyntax.declare (module.file.getD "") name fields).mapError fun e => s!"{ln.location}: {e}"
      let frame ← d.body.foldlM (fun f line => (FrameSyntax.clause f line.words).mapError fun e => s!"{line.location}: {e}") frame
      program := { program with frames := program.frames.push frame }
    | ["import", name] =>
      if d.isPrivate then ln.problem "expected an import, frame, or procedure declaration"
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
      let proc ← d.body.foldlM addStatement { header := ln, name, signature, imports, cold, isPrivate := d.isPrivate }
      if proc.body.isEmpty then ln.problem s!"empty procedure {name}"
      if proc.labels.any (fun l => l.2 ≥ proc.body.size) then
        ln.problem s!"label without an instruction at end of {name}"
      program := { program with procs := program.procs.push proc }
    | _ => ln.problem "expected an import, frame, or procedure declaration"
  return program

def parse (source : String) (file : Option String := none) : Result Document :=
  Source.parse source file >>= parseModule

end Vive.Frontend
