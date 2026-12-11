-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Callees
import Vive.Surface.Authoring.Definition
import Vive.Surface.Authoring.Query
import Vive.Surface.Driver.FrameInput
import Vive.Surface.Driver.FrameSignature

namespace Vive.Surface.Authoring
open Lean Driver.FrameRequest

private structure FrameDocument where
  text : Document
  ranges : Std.HashMap (Nat × Nat) Definition

private def frameDocument (path src : String) : Except String FrameDocument := do
  let doc := Document.ofString src
  let mut rows := Array.replicate doc.starts.size #[]
  for t in ← lexFrame path src 1 do
    unless t.text == "<eof>" do rows := rows.modify (t.line-1) (·.push t)
  unless Preamble.present src do return ⟨doc,doc.lineRanges rows⟩
  let mut ranges := doc.frameRanges rows
  let (parsed,_) ← readGraphUnit path src path
  for d in parsed.declarations do
    if d.bodySpan.isSome then ranges := ranges.insert d.name.toSite.key (doc.valueRange d)
  return ⟨doc,ranges⟩

private structure Member where
  proc : Core.Proc
  calls : Array String
  deriving Inhabited

/-- A selector identifies the source declaration even when another file
    defines a private procedure with the same name. -/
private def members (i : Input) (labels : Std.HashMap String String) (structured : Bool) :
    Except String (Std.HashMap String Member × Std.HashMap String String) := do
  let mut names : Std.HashMap String String := {}
  for q in i.checked.procs do
    let p := q.decl
    let file := p.issuedIn.getD p.origin
    let name := if some file == i.root.file then p.sourceName
                else labels.getD file file ++ "::" ++ p.sourceName
    names := names.insert p.name name
  let mut out := {}
  for q in i.checked.procs do
    let mut calls := #[]
    if structured then
      let edges ← q.callSites
      let targets := edges.map fun (target,_) => names.get! target
      calls := (Std.HashSet.ofList targets).toArray.qsort
    out := out.insert (names.get! q.decl.name) ⟨q.decl,calls⟩
  return (out,names)

private structure FrameSources where
  labels : Std.HashMap String String
  scopes : Std.HashMap String (Thunk (Except String Frame.Callables))
  documents : Std.HashMap String (Thunk (Except String FrameDocument))

private def frameRow (s : FrameSources) (m : Member) (name : String) (selected : Bool) : Except String Json := do
  let p := m.proc
  let file := p.issuedIn.getD p.origin
  let mut row := Json.mkObj [("public",toJson (!p.isPrivate)),("source",toJson (s.labels.getD file file))]
  if selected then row := row.setObjVal! "calls" (toJson m.calls)
  let generated := (row.setObjVal! "kind" "generated").setObjVal! "body" "no single authored body"
  let some env := s.scopes[file]? | return generated
  let scope ← env.get
  let some c := scope.own[p.sourceName]? | return generated
  let sig := Driver.frameSignatureInfo scope p.sourceName c
  let source := s.labels.getD sig.file sig.file
  row := row.mergeObj (Json.mkObj [("kind",toJson sig.kind),("source",toJson source),("line",toJson sig.line)])
  if c.logical then
    let params := sig.parameters.map fun p => [p.name,p.type,p.mode] ++ p.default?.toList.map toString
    row := row.mergeObj <| Json.mkObj [("parameters",toJson params),("success",toJson sig.success),
                                      ("failure",toJson sig.failure)]
  else row := row.setObjVal! "frame" (toJson sig.frame)
  if sig.kind == "foreign" then return row.setObjVal! "body" "foreign declaration"
  unless selected do return row.setObjVal! "body" (toJson ("omitted; use --expand " ++ name))
  if let some text := s.documents[sig.file]? then
    let doc ← text.get
    if let some span := doc.ranges[(sig.line,sig.column)]? then
      return row.mergeObj <| Json.mkObj [
        ("header",toJson (doc.text.extractCharacters span.start span.body)),
        ("body",toJson (doc.text.extractCharacters span.body span.stop))]
  return row.setObjVal! "body" "no single authored body"

/-- A mixed module can also contain value functions. Their nominal contracts
    and template instances still belong to the value checker. -/
def frameEntry (i : Input) (scope : Frame.Callables) (entry : String) : Bool :=
  match i.files.frames[i.root.file.get!]? with
  | none => true
  | some m => entry.contains ':' || (scope.find? entry).any fun c =>
      c.modulePath != i.root.file || m.bodies.contains (c.origin.number,c.origin.column)

def frameContext (i : Input) (scope : Frame.Callables) (files : CapturedSources)
    (q : ContextQuery) : Except String Json := do
  let labels := Std.HashMap.ofList (files.capture.logicalFiles.toList.reverse.map fun (name,path) => (path,name))
  let (table,selectors) ← members i labels q.structured
  let aliases := i.files.names[i.root.file.get!]?.map (·.procedures) |>.getD {}
  let q := q.resolve fun name =>
    if table.contains name || !scope.contains name then name
    else selectors.getD (aliases.getD name name) name
  let bodies ← q.select (fun name => do
    let some m := table[name]? | throw s!"E_ENTRY: procedure does not exist: {name}"
    return m) (fun m => m.calls.toList)
  let report := fun fields => Json.mkObj [("profile","frame"),("description",
    q.description i.name [("core_admission","checked"),("calls","direct checked targets")] fields)]
  unless q.structured do return report []
  let mut visible := bodies
  for name in bodies do visible := visible.insertMany table[name]!.calls
  let scopes := Std.HashMap.ofList <| i.files.texts.map fun (path,_) =>
    (path,Thunk.mk fun _ => if some path == i.root.file then .ok scope else i.files.callScope path)
  let documents := files.texts.map fun path src => Thunk.mk fun _ => frameDocument path src
  let ctx : FrameSources := ⟨labels,scopes,documents⟩
  let rows ← visible.toList.mapM fun name => do
    return (name,← frameRow ctx table[name]! name (bodies.contains name))
  let callers := table.toArray.filterMap fun (name,m) => if m.calls.contains q.entry then some name else none
  return report [("functions",Json.mkObj rows),("callers",toJson callers.qsort),
    ("omitted_functions",toJson (table.size-visible.size))]

end Vive.Surface.Authoring
