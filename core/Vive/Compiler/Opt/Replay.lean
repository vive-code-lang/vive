-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.Correspondence.Equality
import Vive.Compiler.Opt.Frame
import Vive.Compiler.Opt.Request
import Vive.Compiler.Opt.Selection
import Vive.JsonInput

namespace Vive.Compiler.Opt
open Core Lean

structure ModuleImage where
  origin : String
  dependencies : List String
  lines : Array String
  surface : Option Surface.ModuleCapture := none
  deriving FromJson, ToJson, Inhabited

/-- Linked declarations authenticate frame layouts and compiler-issued operations.
    The editable graph contains executable instructions and both ordinary exits. -/
structure Snapshot where
  root : String
  modules : Array ModuleImage
  frames : Array Frame
  lexicalSources : Array (String × String) := #[]
  probe? : Option ProbeCase := none
  deriving FromJson, ToJson

def Snapshot.withProbe (s : Snapshot) (input : ProbeInput) (failure : Option ProbeFailure := none) : Snapshot :=
  {s with probe? := some {toProbeInput := input, failure}}

private def Snapshot.source (s : Snapshot) : Result Checked := do
  let texts := s.modules.toList.map fun m => (m.origin,String.intercalate "\n" m.lines.toList)
  let files : Source.Files := {
    texts
    lexicalTexts := Std.HashMap.ofList s.lexicalSources.toList
    dependencies := Std.HashMap.ofList (s.modules.toList.map fun m => (m.origin,m.dependencies))
  }
  let captures := s.modules.filterMap (fun m => m.surface.map (m.origin,·))
  Compiler.fromFiles (← files.restore captures)

/-- The checked module images and the frames they issue before any block edits. -/
structure Snapshot.Linked where
  entry : Root
  frames : Array Frame

private def Root.link (entry : Root) : Result Snapshot.Linked := do
  let (graph,_) ← entry.concrete.get
  return ⟨entry,graph.procs.toArray.map Frame.ofProc⟩

def Snapshot.link (s : Snapshot) : Result Snapshot.Linked := do
  let entry : Root := {program := ← s.source, name := s.root}
  entry.link

deriving instance DecidableEq for ResidentCall

/-- An untouched worker keeps its source labels unless the checker has
    inserted copies or loan ends. Bind calls to their checked symbols:
    two modules may have used the same spelling for private callees. -/
private def Frame.originalDeclaration (frame : Frame) (p : CheckedProc) : Result Proc := do
  if !p.decl.stagedResults.isEmpty || !p.decl.valueInputs.isEmpty then
    return ← frame.declaration frame p
  let mut d := p.decl
  for h : pc in [:p.code.size] do
    match p.code[pc] with
    | .step (.endLoans _) .. => return ← frame.declaration frame p
    | .step (.call name ..) .. =>
      let line := d.body[pc]!
      unless line.words[1]? == some name do
        d := {d with body := d.body.set! pc (Check.retargetWorker name line)}
    | _ => pure ()
  return d

def Snapshot.Linked.admit (linked : Snapshot.Linked) (frames : Array Frame) : Result Root := do
  let (graph,_) ← linked.entry.concrete.get
  unless frames.map (·.name) == linked.frames.map (·.name) do
    throw "concrete closure disagrees with the linked declarations; use opt refresh after editing a module"
  let mut edits : Std.HashMap String Proc := {}
  for f in frames, p in graph.procs, original in linked.frames do
    unless original.matchesLayout f do throw s!"{f.name}: frame disagrees with its linked declaration"
    if original.blocks != f.blocks then edits := edits.insert f.name (← f.declaration original p)
  if edits.isEmpty then return linked.entry
  let procs ← (graph.procs.zip linked.frames.toList).mapM fun (p,frame) => do
    if let some changed := edits[p.decl.name]? then return changed
    frame.originalDeclaration p
  let result ← Core.check {records := graph.records,procs}
  unless graph.residentEdits = result.residentEdits do
    throw "resident call admission depends on linked declarations; edit the module and use opt refresh"
  let reader := result.instanceReader
  for p in graph.procs do
    unless edits.contains p.decl.name do
      let other ← reader.procedure p.decl.name
      unless p.code = other.code do
        throw s!"{p.decl.name}: readmission changed an untouched worker; edit the linked declaration"
  return {program := result, name := linked.entry.name}

/-- A saved graph uses concrete symbols, even for requests that name
    the original generic worker. Resolve that name before applying edits. -/
def Snapshot.Linked.resolveWorker (linked : Snapshot.Linked) (r : Request) : Result Request := do
  if r.worker.isNone then return r
  let chosen ← linked.entry.select r.worker
  return {r with worker := some chosen.worker}

/-- Keep the exact loaded module images until the probe finishes so a failing
    case can capture them even if the on-disk sources changed during compilation. -/
inductive ProgramInput where
  | files (images : Source.Files)
  | snapshot (graph : Snapshot)

def ProgramInput.admit (input : ProgramInput) (r : Request) : Result (Request × Root) := do
  match input with
  | .files images => return (r, {program := ← Compiler.fromFiles images, name := r.root})
  | .snapshot s =>
    let linked ← s.link
    return (← linked.resolveWorker r, ← linked.admit s.frames)

private def Snapshot.Linked.capture (linked : Snapshot.Linked) (files : Source.Files) : Snapshot :=
  let modules := files.texts.toArray.map fun (name,text) =>
    {origin := name,dependencies := files.dependencies[name]?.getD [],lines := (text.splitOn "\n").toArray,
     surface := files.surfaceCaptures[name]? : ModuleImage}
  let lexicalSources := (files.sourceTexts.drop files.texts.length).toArray
  {root := linked.entry.name, frames := linked.frames, modules, lexicalSources}

/-- Save the exact input of an admitted probe, including any graph edits. -/
def ProgramInput.capture (input : ProgramInput) (entry : Root) : Result Snapshot := do
  match input with
  | .files images => return (← entry.link).capture images
  | .snapshot s => return s

/-- Fresh source issues its frames during capture. A saved graph is linked
    against its embedded declarations before inspecting or applying edits. -/
def ProgramInput.link (input : ProgramInput) (r : Request) : Result (Snapshot × Snapshot.Linked) := do
  let (s,linked) ← match input with
    | .files images => do
      let (_,entry) ← input.admit r
      let linked ← entry.link
      pure (linked.capture images, linked)
    | .snapshot s => pure (s, ← s.link)
  let saved := (s.probe?.map (·.toProbeInput)).getD {}
  return (if saved == r.toProbeInput then s else s.withProbe r.toProbeInput, linked)

def Snapshot.edit (s : Snapshot) (linked : Snapshot.Linked) (r : Request) (replacement : String) : Result Snapshot := do
  let chosen ← linked.entry.select r.worker
  let name := chosen.worker
  let p ← chosen.graph.procedure name
  let some i := s.frames.findIdx? (·.name == name) | throw s!"unknown concrete worker {name}"
  let blocks := s.frames[i]!.blocks
  let some site := r.site | throw "select an instruction with --at"
  let selected := selectSites p.decl.origin site blocks.size
    (fun pc => blocks[pc]!.template.bind (p.decl.body[·]?))
    (fun pc => some blocks[pc]!.instruction)
  let [pc] := selected
    | throw "edit needs exactly one saved block; use --at PC or a unique source selector"
  return {s with frames := s.frames.modify i fun f => {f with blocks := f.blocks.modify pc fun b => {b with instruction := replacement}}}

def readSnapshot (path : System.FilePath) : IO Snapshot := do
  IO.ofExcept (fromJson? (← JsonInput.readFile path))

def writeSnapshot (s : Snapshot) (path : System.FilePath) :=
  IO.FS.writeFile path ((toJson s).pretty ++ "\n")

end Vive.Compiler.Opt
