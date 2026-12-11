import Vive.Compiler.Load
import Vive.Compiler.Correspondence.Equality
import Vive.Compiler.Opt.Request
import Vive.Compiler.Opt.Selection
import Vive.JsonInput

namespace Vive.Compiler.Opt
open Core Lean

structure Block where
  instruction : String
  success : Option Nat := none
  refusal : Option Nat := none
  sourceLine : Option Nat := none
  template : Option Nat := none
  deriving FromJson, ToJson, Inhabited, BEq

structure FrameSlot where
  name : String
  type : String
  entry : Bool
  success : Bool
  refusal : Bool
  origins : List String
  pairedFrom : Option (String × String) := none
  deriving FromJson, ToJson, Inhabited, BEq

structure Frame where
  name : String
  slots : List FrameSlot
  blocks : Array Block
  deriving FromJson, ToJson, Inhabited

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

private def label (n : Nat) := s!"ir{n}"

private structure Names where
  print : Std.HashMap String String
  read : Std.HashMap String String

private def names (d : Proc) : Names := Id.run do
  let body := ValueInputs.bodyScope d
  let mut prefix_ := "%"
  while d.slots.any (fun s => s.name.startsWith prefix_) do prefix_ := prefix_ ++ "%"
  let mut spell := {}
  let mut read := {}
  for ((inside,actual),i) in (body.slots.zip d.slots).zipIdx do
    let external := if actual.name.contains ' ' then prefix_ ++ toString i else actual.name
    spell := spell.insert inside.name external
    read := read.insert external actual.name
  return ⟨spell,read⟩

private def raw (p : CheckedProc) (pc : Nat) :=
  p.decl.body[pc]!.words.takeWhile fun w => !["->","else","?"].contains w

private def blockOf (p : CheckedProc) (n : Names) (pc : Nat) (ins : Instr) : Block := Id.run do
  let loc := (p.decl.body[pc]!.location.splitOn ":").getLast?.bind String.toNat?
  match ins with
  | .ret ok => return ⟨if ok then "return ok" else "return err",none,none,loc,some pc⟩
  | .jump dst => return ⟨"jump",some dst,none,loc,some pc⟩
  | .fault => return ⟨"fault",none,none,loc,some pc⟩
  | .step op yes no =>
    let words := raw p pc
    let words := match op, words with
      | .call callee _ _ _, _ :: _ :: args =>
        let line := p.decl.body[pc]!
        let op := line.effectLimit.elim (if line.isolatedCall then "call.isolated" else "call") Core.Effects.callSpelling
        [op,callee] ++ args.map (fun w => n.print.getD w w)
      | _, head :: args => head :: args.map (fun w => n.print.getD w w)
      | _, [] => []
    return ⟨String.intercalate " " words,some yes,if op.mayFail then some no else none,loc,some pc⟩

private def frameOf (p : CheckedProc) : Frame :=
  let n := names p.decl
  let slots := ((ValueInputs.bodyScope p.decl).slots.zip p.decl.slots).zipIdx.map fun ((inner,s),i) =>
    let formal := i < p.decl.args.length
    ⟨n.print.get! inner.name,s.ty.spelling,formal && s.live,formal && p.decl.liveOnExit true s,
      formal && p.decl.liveOnExit false s,s.roots,s.productRoots?⟩
  ⟨p.decl.name,slots,p.code.mapIdx (blockOf p n)⟩

private def wordsOf (text : String) : Result (List String) := do
  let parsed ← Source.parse ("proc fragment in dummy:word ok dummy err dummy\n" ++ text ++ "\nend")
  let [d] := parsed.declarations.toList | throw "expected one instruction"
  let [line] := d.body.toList | throw "expected one instruction"
  return line.words

private def Frame.declaration (f original : Frame) (p : CheckedProc) : Result Proc := do
  let n := names p.decl
  let mut body := #[]
  let mut labels := []
  unless p.decl.byteMap.isNone && p.decl.childWindows.isEmpty && p.decl.nativeLeaf.isNone && p.decl.body.all (fun l => l.grantCut.isNone && !l.totalFork) do
    throw s!"{f.name}: edit this compiler-issued frame through its linked declaration"
  for h : pc in [:f.blocks.size] do
    let b := f.blocks[pc]
    labels := (label pc,body.size) :: labels
    for dst in b.success.toList ++ b.refusal.toList do
      unless dst < f.blocks.size do throw s!"{f.name} [{pc}]: edge outside the procedure"
    let prev := b.template.bind (original.blocks[·]?)
    if b.template.isSome && prev.isNone then throw s!"{f.name} [{pc}]: unknown instruction template"
    if let some template := prev then
      unless b.sourceLine == template.sourceLine do throw s!"{f.name} [{pc}]: template source line differs"
    let old := b.template.bind (p.decl.body[·]?)
    let permission := b.instruction.startsWith "call.permit["
    let words ← if prev.any (·.instruction == b.instruction) && b.success.isSome && b.instruction != "jump" then do
      -- Internal tokens come only from the admitted instruction, never the file.
      let pc := b.template.get!
      let spell := fun w => n.read.getD (n.print.getD w w) w
      match p.code[pc]!, raw p pc with
      | .step (.call callee _ _ _) .., _ :: _ :: args => pure (["call",callee] ++ args.map spell)
      | _, op :: args => pure (op :: args.map spell)
      | _, [] => throw "missing instruction"
    else do
      match ← wordsOf b.instruction with
      | "call" :: callee :: args | "call.isolated" :: callee :: args => pure (["call",callee] ++ args.map fun w => n.read.getD w w)
      | op :: args =>
        if permission then
          let callee :: actuals := args | throw "restricted call requires a named target"
          pure ("call" :: callee :: actuals.map fun w => n.read.getD w w)
        else pure (op :: args.map fun w => n.read.getD w w)
      | [] => throw "missing instruction"
    if ["return","fault"].contains (words.headD "") && (b.success.isSome || b.refusal.isSome) then
      throw s!"{f.name} [{pc}]: terminal instruction has a successor"
    if words == ["jump"] && (b.success.isNone || b.refusal.isSome) then
      throw s!"{f.name} [{pc}]: jump needs one successor"
    let ops ← match b.success,b.refusal with
      | some yes, some no => pure [words ++ ["->",label yes,label no]]
      | some yes, none =>
        if words == ["jump"] then pure [["jump",label yes]]
        else pure ([words] ++ (if yes == pc+1 then [] else [["jump",label yes]]))
      | none, none =>
        if [["return","ok"],["return","err"],["fault"]].contains words then pure [words]
        else throw s!"{f.name} [{pc}]: missing successor"
      | none, some _ => throw "refusal requires a success edge"
    for op in ops do
      let isolatedCall := op.head? == some "call" && b.instruction.startsWith "call.isolated "
      let effectLimit ← if permission && op.head? == some "call" then
          some <$> Core.Effects.parseLimit (b.instruction.splitOn " ").head! (words.drop 2)
        else pure none
      body := body.push {content := op, isolatedCall, effectLimit, location := (old.map (·.location)).getD s!"{f.name}:{pc}"}
  return {p.decl with body,labels := labels.reverse,valueInputs := [],stagedResults := []}

private def FrameSlot.agrees (issued saved : FrameSlot) : Bool :=
  if issued == saved then true else
    -- Earlier snapshots recorded the first field role. The embedded, checked
    -- declaration supplies the complete association when reading that layout.
    issued.pairedFrom.any fun (left,_) =>
      saved == {issued with origins := [left], pairedFrom := none}

/-- The checked module images and the frames they issue before any block edits. -/
structure Snapshot.Linked where
  entry : Root
  frames : Array Frame

def Snapshot.link (s : Snapshot) : Result Snapshot.Linked := do
  let program ← s.source
  let concrete ← program.reachableNamed s.root
  let entry : Root := {program, name := s.root, concrete := Thunk.pure (.ok concrete)}
  return ⟨entry,concrete.1.procs.toArray.map frameOf⟩

deriving instance DecidableEq for ResidentCall

def Snapshot.Linked.admit (linked : Snapshot.Linked) (frames : Array Frame) : Result Root := do
  let (graph,_) ← linked.entry.concrete.get
  unless frames.map (·.name) == linked.frames.map (·.name) do
    throw "concrete closure disagrees with the linked declarations; use opt refresh after editing a module"
  let mut edits : Std.HashMap String Proc := {}
  for f in frames, p in graph.procs, original in linked.frames do
    unless original.slots.length == f.slots.length && (original.slots.zip f.slots).all (fun (a,b) => a.agrees b) do throw s!"{f.name}: frame disagrees with its linked declaration"
    if original.blocks != f.blocks then edits := edits.insert f.name (← f.declaration original p)
  if edits.isEmpty then return linked.entry
  let procs ← (graph.procs.zip linked.frames.toList).mapM fun (p,frame) => do
    if let some changed := edits[p.decl.name]? then return changed
    if !p.decl.stagedResults.isEmpty || !p.decl.valueInputs.isEmpty then
      return ← frame.declaration frame p
    return p.decl
  let result ← Core.check {records := graph.records,procs}
  unless graph.residentEdits = result.residentEdits do
    throw "resident call admission depends on linked declarations; edit the module and use opt refresh"
  for p in graph.procs do
    unless edits.contains p.decl.name do
      let other ← result.procedure p.decl.name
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

private def captureFiles (files : Source.Files) (source : Checked) (root : String) : Result Snapshot := do
  let frames := (← source.reachable root).procs.toArray.map frameOf
  let modules := files.texts.toArray.map fun (name,text) =>
    {origin := name,dependencies := files.dependencies[name]?.getD [],lines := (text.splitOn "\n").toArray,
     surface := files.surfaceCaptures[name]? : ModuleImage}
  let lexicalSources := (files.sourceTexts.drop files.texts.length).toArray
  return {root, modules, frames, lexicalSources}

def ProgramInput.capture (input : ProgramInput) (r : Request) (checked : Option Checked := none) : Result Snapshot := do
  let s ← match input with
    | .snapshot s => pure s
    | .files images => do
      let p ← match checked with
        | some p => pure p
        | none => Compiler.fromFiles images
      captureFiles images p r.root
  if (s.probe?.map (·.toProbeInput)).getD {} == r.toProbeInput then return s
  return s.withProbe r.toProbeInput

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
