-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Holes.Match
import Vive.Surface.Authoring.Sites

namespace Vive.Editor.Holes
open Core
open Compiler.Inspect (Effects)
open Lean (Json toJson)

private def short (name : String) := (name.splitOn ".").getLast!

private def headSite (d : Source.Declaration) :=
  (d.header.file.getD "",d.header.number,d.header.column)

/-- Resolve source spellings against the same imports and implementations as
    ordinary navigation. An unrelated private helper is never a candidate. -/
private def spellings (p : Edits.Program) (doc : Document) (idx? : Option Index) : Result (Std.HashMap (String × Nat × String) String) := do
  let mut names := {}
  if let some files := p.files? then
    let scope ← files.callScope doc.path
    for (n,c) in scope.toList do
      if let some path := c.modulePath then
        names := names.insert (path,c.origin.number,short n) n
    if let some cap := files.surfaceCaptures[doc.path]? then
      let g ← Surface.ModuleGraph.restore cap (.ofList files.sourceTexts)
      let root := g.modules[0]!.parsed
      for u in g.modules do
        let some alias := root.imports.find? (·.path.text == u.parsed.name.text) | continue
        for d in u.parsed.declarations do
          if d.isPublic then
            names := names.insert (u.path,d.name.line,d.name.text) (alias.alias.text ++ "." ++ d.name.text)
  if let some idx := idx? then
    for (n,sym) in idx.globals do
      let some location := sym.location | continue
      let some path := System.Uri.fileUriToPath? location.uri | continue
      names := names.insert (path.toString, location.range.start.line+1, short n) n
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
    let some spelling := if same then some name else names[(physical,line,name)]? | continue
    let value := p.authored.values[headSite d]?.bind fun values => do
      if values.size == 1 then return values[0]!
      values.find? (·.fn.decl.name.text == q.decl.name)
    peers := peers.insert q.decl.name ⟨spelling,q,c,value⟩
  return (peers,local_)

private def constraints (ctx : Context) (q : CheckedProc) :=
  (ctx.program.requirements.getD q.decl.name []).map (Declarations.requirement false)

private def report (input : Edits.Program) (doc : Document) (holes : Array Hole)
    (cursor? : Option Hole) : Result (Array Json) := do
  let p := input.checked
  let idx? := input.project?.bind (·.index? doc)
  let (peers,decls) ← bindings input doc idx?
  let marks := Std.HashMap.ofList (holes.toList.map fun h => (h.marker,h))
  let mut points := #[]
  let mut edges := []
  let mut unfinished := []
  for q in p.procs do
    for (n,_) in ← q.callSites do edges := (q.decl.name,n) :: edges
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
  let effects ← Effects.ofChecked p
  let ctx : Context := ⟨input,effects,Requirements.Context.ofProgram p effects.faults (some effects.workers),
    p.declarations,eligible.mergeSort (·.spelling < ·.spelling),
    (idx?.map (·.typeNames)).getD {}, Std.HashSet.ofList (doc.rows.flatten.toList.map (·.text))⟩
  let mut reports : Std.HashMap String (Array Json) := {}
  for (q,decl,sites) in points do
    let states ← Compiler.Inspect.sites p q effects (sites.map Prod.fst)
    let targets := sites.filterMap fun (_,_,target) => (target.bind (·.value?)).map (·.fn.decl.name.text)
    let scopes := (peers[q.decl.name]?.bind (·.value?)).map fun v =>
      Surface.Authoring.callScopes v.fn (.ofList targets)
    let grantReport := toJson (effects.report q (q.decl.params.map Ty.var))
    for ((pc,hole,target),snapshot) in sites.zip states do
      let details ← if let some callee := target then do
        let some v := callee.value? | throw s!"{hole.name}: missing Surface type"
        let some visible := scopes.bind (·[v.fn.decl.name.text]?) | throw s!"{hole.name}: missing expression site"
        pure (valueReply ctx visible v)
      else frameReply ctx q pc decl hole snapshot
      let state := toJson snapshot.report
      let fields ← ["slots","owners","heldGrants","reachable"].mapM fun key => do return (key,← state.getObjVal? key)
      let result := Json.mkObj <| fields ++ [
        ("name",toJson hole.name),("range",toJson hole.range),("entry",toJson q.decl.sourceName),
        ("grants",← grantReport.getObjVal? "grants"),("requirements",toJson (constraints ctx q))]
      reports := reports.alter hole.name fun old => some ((old.getD #[]).push (result.mergeObj details))
  let mut rows := #[]
  let requested := if let some h := cursor? then #[h] else holes
  for h in requested do
    let some rs := reports[h.name]? | throw s!"{h.name}: no checked operation for this hole"
    rows := rows ++ rs
  return rows

/-- Both the CLI and completion use the same admitted overlay. -/
private def checkDraft (doc : Document) (texts : Std.HashMap String String) (project : Option Project)
    (draft : Draft) (cursor? : Option Hole := none) : IO (Array Json) := do
  let input ← Edits.load ⟨doc.path,(project.map (·.packages)).getD #[],
    (texts.insert doc.path draft.source).toList⟩
  let some (_,checked) := input.docs.toList.find? (·.2.path == doc.path)
    | throw (IO.userError "file is outside the selected program")
  if draft.remaining.isEmpty then return #[]
  IO.ofExcept (report input checked draft.remaining cursor?)

def query (doc : Document) (texts : Std.HashMap String String) (project : Option Project)
    (fills : List (String × String)) : IO Json := do
  let holes ← IO.ofExcept (discover doc)
  let draft ← IO.ofExcept (overlay doc holes fills)
  let rows ← checkDraft doc texts project draft
  let complete := draft.remaining.isEmpty
  return Json.mkObj [("status",toJson (if complete then "complete" else "incomplete")),
    ("admitted",toJson complete),("holes",toJson rows),("edits",toJson draft.edits)]

def completion (doc : Document) (texts : Std.HashMap String String) (project : Option Project)
    (holes : Array Hole) (h : Hole) : IO Json := do
  let draft ← IO.ofExcept (overlay doc holes [])
  let rows ← checkDraft doc texts project draft (some h)
  let options ← IO.ofExcept (rows[0]!.getObjValAs? (Array Json) "completions")
  return .arr <| options.map fun item =>
    let text := (Surface.Driver.string? item "text").get!
    let edit : Lean.Lsp.TextEdit := {range := h.range,newText := text}
    Json.mkObj [("label",toJson text),("textEdit",toJson edit)]

private structure Options where
  project : Array String := #[]
  fills : List (String × String) := []

private def options (opts : Options) : List String → Option Options
  | [] => some opts
  | "--fill" :: name :: text :: rest => options {opts with fills := (name,text) :: opts.fills} rest
  | "--project" :: path :: rest => options {opts with project := #[path] ++ opts.project} rest
  | "--feature" :: name :: rest => options {opts with project := opts.project ++ #["--feature",name]} rest
  | _ => none

def command (args : List String) : IO UInt32 := do
  let usage := "viveLsp --holes FILE [--project DIR [--feature NAME]...] [--fill NAME EXPRESSION]..."
  let file :: flags := args | IO.eprintln usage; return 2
  let some opts := options {} flags | IO.eprintln usage; return 2
  try
    let path ← IO.FS.realPath file
    let doc := Document.parse path.toString (← IO.FS.readFile path)
    let project ← if opts.project.isEmpty then pure none else some <$> Project.load opts.project
    IO.println (← query doc {} project opts.fills).compress
    return 0
  catch e =>
    IO.eprintln (Json.mkObj [("status","rejected"),("admitted",false),("reason",toJson e.toString)]).compress
    return 2

end Vive.Editor.Holes
