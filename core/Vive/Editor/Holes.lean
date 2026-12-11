-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Editor.Holes.Match
import Vive.Surface.Authoring.Sites

namespace Vive.Editor.Holes
open Core
open Compiler.Inspect (Effects)
open Lean (Json toJson)
open Identifier (short)

private def headSite (d : Source.Declaration) :=
  (d.header.file.getD "",d.header.number,d.header.column)

/-- Resolve source spellings against the same imports and implementations as
    ordinary navigation. An unrelated private helper is never a candidate. -/
private def spellings (p : Edits.Program) (doc : Document) (idx? : Option Index) : Result (Std.HashMap (String × Nat × String) String) := do
  let choose := fun n (previous : Option String) => some (previous.elim n (Surface.Driver.preferredSpelling n))
  let mut names := {}
  if let .file _ files _ := p.admission then
    let scope ← files.callScope doc.path
    for (n,c) in scope.toList do
      if let some path := c.modulePath then
        names := names.alter (path,c.origin.number,short n) (choose n)
  if let some idx := idx? then
    for (n,sym) in idx.globals do
      if (idx.calls.missingImport? n).isSome then continue
      let some location := sym.location | continue
      let some path := System.Uri.fileUriToPath? location.uri | continue
      names := names.alter (path.toString,location.range.start.line+1,short n) (choose n)
  return names

private def bindings (p : Edits.Program) (doc : Document) (idx? : Option Index) : Result (Std.HashMap String Peer × Std.HashMap String Source.Declaration) := do
  let names ← spellings p doc idx?
  let declarations := p.declarations
  let mut peers := {}
  let mut local_ := {}
  for q in p.checked.procs do
    let some (file,line) := sourceLine? q.decl.location | continue
    let some d := declarations[(file,line,q.decl.sourceName)]? | continue
    let some proc := d.procedure | continue
    let (_,c) ← Surface.Frame.Callable.ofProcedure d.header proc
    let physical := (p.docs[file]?.map (·.path)).getD file
    let name := short q.decl.sourceName
    let same := physical == doc.path
    if same then local_ := local_.insert q.decl.name d
    -- A declared empty value is reachable by type, including across imports.
    let empty := d.emptyValue?.isSome
    let value := p.authored.values[headSite d]?.bind fun values => do
      if values.size == 1 then return values[0]!
      values.find? (·.fn.decl.name.text == q.decl.name)
    let spelling? := if same || empty then some name else
      (value.bind fun v => p.authored.names?.bind (·.lookup? v.fn.decl.name.text)) <|> names[(physical,line,name)]?
    let some spelling := spelling? | continue
    peers := peers.insert q.decl.name ⟨spelling,q,c,value,empty⟩
  return (peers,local_)

private def constraints (ctx : Context) (q : CheckedProc) :=
  (ctx.program.requirements.getD q.decl.name []).map (Declarations.requirement false)

/-- A fill edits the source once. Keep each expansion's bindings and
    effects, but only offer text proposed by every expansion. -/
private def sharedChoices (rows : Array Reply) : Array Reply := Id.run do
  if rows.size ≤ 1 then return rows
  let mut common := Std.HashSet.ofList (rows[0]!.options.map (·.text))
  for i in [1:rows.size] do
    let mut shared : Std.HashSet String := {}
    for option in rows[i]!.options do
      if common.contains option.text then shared := shared.insert option.text
    common := shared
  return rows.map fun row => {row with options := row.options.filter fun s => common.contains s.text}

private def report (input : Edits.Program) (doc : Document) (holes : Array Hole)
    (cursor? : Option Hole) : Result (Array Reply) := do
  let p := input.checked
  let idx? := input.project?.bind (·.index? doc)
  let (peers,decls) ← bindings input doc idx?
  let marks := Analysis.toMapArray holes fun h => (h.marker,h)
  let effects ← Effects.ofChecked p
  let requirements := Requirements.Context.ofProgram p effects.faults (some effects.workers)
  let mut points := #[]
  let mut edges := []
  let mut generic := []
  let mut unfinished := []
  for q in p.procs do
    for (n,types) in ← q.callSites do
      edges := (q.decl.name,n) :: edges
      unless types.isEmpty do
        let params := requirements.procs[n]!.decl.params
        generic := (n,Requirements.Call.mk q.decl.name q.decl.location (params.zip types)) :: generic
    let some decl := decls[q.decl.name]? | continue
    if marks.contains (short q.decl.sourceName) then
      unfinished := q.decl.name :: unfinished
      continue
    let mut sites := #[]
    for (name,pc) in q.decl.labels do
      if let some h := marks[name]? then sites := sites.push (pc,h,none)
    for (op,pc) in q.code.zipIdx do
      let .step (.call n ..) .. := op | continue
      let some target := peers[n]? | continue
      if let some h := marks[target.spelling]? then sites := sites.push (pc,h,some target)
    if sites.isEmpty then continue
    -- All unfinished procedures and their callers are ineligible, even
    -- when the editor asks for completions at a single marker.
    unfinished := q.decl.name :: unfinished
    if let some cursor := cursor? then
      sites := sites.filter (fun (_,h,_) => h.marker == cursor.marker)
      if sites.isEmpty then continue
    points := points.push (q,decl,sites.toList)
  let dependent := Std.HashSet.ofList (← Core.dependents edges unfinished)
  let eligible := peers.toList.filterMap fun (name,target) =>
    if dependent.contains name || target.worker.decl.capabilities.used then none else some target
  let lookup? := match input.authored.names? with
    | some names => names.lookup?
    | none =>
      let names := (idx?.map (·.typeNames)).getD {}
      fun n => names[n]?
  let display := (idx?.map Index.valueSpelling).getD (Surface.Driver.valueTypeSpelling lookup?)
  let ctx : Context := ⟨input,effects,requirements,Requirements.indexCalls generic,
    p.declarations,eligible.mergeSort (·.spelling < ·.spelling),
    lookup?,display,Std.HashSet.ofList (doc.rows.flatten.toList.map (·.text))⟩
  let mut reports : Std.HashMap String (Array Reply) := {}
  for (q,decl,sites) in points do
    let states ← Compiler.Inspect.sites p q effects (sites.map Prod.fst)
    let targets := sites.filterMap fun (_,_,target) => (target.bind (·.value?)).map (·.fn.decl.name.text)
    let scopes := (peers[q.decl.name]?.bind (·.value?)).map fun v =>
      Surface.Authoring.callScopes v.fn (.ofList targets)
    let procedure := Thunk.mk fun _ =>
      [("entry",toJson q.decl.sourceName),("grants",toJson (Compiler.Inspect.grantReport q)),
       ("requirements",toJson (constraints ctx q))]
    for ((_,hole,target),snapshot) in sites.zip states do
      let reply ← if let some callee := target then do
        let some v := callee.value? | throw s!"{hole.name}: missing Surface type"
        let some visible := scopes.bind (·[v.fn.decl.name.text]?) | throw s!"{hole.name}: missing expression site"
        pure (valueReply ctx visible v)
      else frameReply ctx q decl hole snapshot
      let fields := Thunk.mk fun _ =>
        let state := (snapshot.stateFields p.records).map fun (key,value) => (key,toJson value)
        [("name",toJson hole.name),("range",toJson hole.range)] ++ procedure.get ++ state ++ reply.fields.get
      let reply := {reply with fields}
      reports := reports.alter hole.name fun old => some ((old.getD #[]).push reply)
  let mut rows := #[]
  let requested := if let some h := cursor? then #[h] else holes
  for h in requested do
    let some rs := reports[h.name]? | throw s!"{h.name}: no checked operation for this hole"
    rows := rows ++ sharedChoices rs
  return rows

structure Sources where
  texts : Std.HashMap String String := {}
  project : Option Project := none
  library? : Option System.FilePath := none

/-- Both the CLI and completion use the same admitted overlay. -/
private def checkDraft (doc : Document) (sources : Sources)
    (draft : Draft) (cursor? : Option Hole := none) : IO (Array Reply) := do
  let texts := sources.texts.insert doc.path draft.source
  let input ← if let some project := sources.project then
    Edits.ofProject (← project.refresh texts (some doc.path))
  else do
    let library? := sources.library?.filter fun _ => Surface.Preamble.present draft.source
    let providers ← Surface.ModuleGraph.providerPaths library?.toList texts
    Edits.ofFile doc.path texts.toList providers (authoring := !draft.remaining.isEmpty)
  let some key := input.documentKey? doc.path
    | throw (IO.userError "file is outside the selected program")
  if draft.remaining.isEmpty then return #[]
  let program ← input.program
  IO.ofExcept (report program program.docs[key]! draft.remaining cursor?)

def query (doc : Document) (sources : Sources)
    (fills : List (String × String)) : IO Json := do
  let holes ← IO.ofExcept (discover doc)
  let draft ← IO.ofExcept (overlay doc holes fills)
  let rows ← checkDraft doc sources draft
  let complete := draft.remaining.isEmpty
  return Json.mkObj [("status",toJson (if complete then "complete" else "incomplete")),
    ("admitted",toJson complete),("holes",toJson rows),("edits",toJson draft.edits)]

def completion (doc : Document) (sources : Sources)
    (holes : Array Hole) (h : Hole) : IO Json := do
  let draft ← IO.ofExcept (overlay doc holes [])
  let rows ← checkDraft doc sources draft (some h)
  let marker := doc.map.source.extract (Document.offset doc.map h.range.start) (Document.offset doc.map h.range.end)
  let options := rows[0]!.options.toArray
  let width := (toString options.size).length
  return .arr <| options.mapIdx fun i suggestion =>
    let rank := String.mk ((toString i).toList.leftpad width '0')
    let edit : Lean.Lsp.TextEdit := {range := h.range,newText := suggestion.text}
    Json.mkObj [("label",toJson suggestion.text),("filterText",toJson marker),
      ("sortText",toJson rank),("textEdit",toJson edit)]

private structure Options where
  project : Array String := #[]
  library? : Option System.FilePath := none
  fills : List (String × String) := []

private def options (opts : Options) : List String → Option Options
  | [] => if opts.library?.isNone || opts.project.isEmpty then some opts else none
  | "--fill" :: name :: text :: rest => options {opts with fills := (name,text) :: opts.fills} rest
  | "--project" :: path :: rest => options {opts with project := #[path] ++ opts.project} rest
  | "--core-library" :: path :: rest => options {opts with library? := some path} rest
  | "--feature" :: name :: rest => options {opts with project := opts.project ++ #["--feature",name]} rest
  | _ => none

def command (args : List String) : IO UInt32 := do
  let usage := "vive holes FILE [--core-library FILE | --project DIR [--feature NAME]...] [--fill NAME EXPRESSION]..."
  let file :: flags := args | IO.eprintln usage; return 2
  let some opts := options {} flags | IO.eprintln usage; return 2
  try
    let path ← IO.FS.realPath file
    let doc := Document.parse path.toString (← IO.FS.readFile path)
    let project ← if opts.project.isEmpty then pure none else some <$> Project.load opts.project
    IO.println (← query doc {project,library? := opts.library?} opts.fills).compress
    return 0
  catch e =>
    IO.eprintln (Json.mkObj [("status","rejected"),("admitted",false),("reason",toJson e.toString)]).compress
    return 2

end Vive.Editor.Holes
