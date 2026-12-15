-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Callees
import Vive.Surface.Authoring.Graph
import Vive.Analysis.Reachable.Fold
import Vive.Surface.Driver.FrameTypes
import Vive.Surface.Driver.AuthoredFrames

namespace Vive.Surface.Authoring
open Lean Driver.FrameRequest

private abbrev Ranges := Std.HashMap (Nat × Nat) Definition

/-- Zero-based lines, with an exclusive stop. A static table's header
    can occupy several lines before its first generated declaration. -/
private structure FamilyRange where
  header : Nat
  first : Nat
  stop : Nat
  name? : Option String := none

private def familyRanges (path src : String) : Except String (Array FamilyRange) := do
  let lines := Source.Comments.templateRows src
  let hidden := Source.Comments.templateMask lines
  let mut out := #[]
  if lines.any (fun l => Frame.FamilyDirective.defines l.toSubstring) then
    for (name,f) in ← Frame.Collection.run path lines hidden do
      if f.statements || f.assembly then continue
      let first := f.firstLine-1
      out := out.push ⟨first-1,first,first+f.body.size,some name⟩
  for (line,i) in lines.zipIdx do
    if hidden.contains (i+1) || line.front.isWhitespace || !Frame.FamilyDirective.selection line.toSubstring then continue
    let (_,first) ← Frame.StaticBlock.header path lines i
    let body ← Frame.FamilyBody.read path lines first
    out := out.push ⟨i,first,body.stop,none⟩
  return out

private structure FrameDocument where
  text : Document
  ranges : Ranges
  families : Thunk (Except String (Array FamilyRange)) := Thunk.pure (.ok #[])

private def frameDocument (path src : String) : Except String FrameDocument := do
  let doc := Document.ofString src
  let mut rows := Array.replicate doc.starts.size #[]
  for t in ← lex path src 1 do
    unless t.text == "<eof>" do rows := rows.modify (t.line-1) (·.push t)
  let families := Thunk.mk fun _ => familyRanges path src
  return {text := doc,ranges := doc.lineRanges rows,families}

/-- A family worker points into the original template. Keep one exact,
    unexpanded definition even when several workers select that template. -/
private def FrameDocument.family? (doc : FrameDocument) (source : String) (line : Nat) :
    Except String (Option (String × Thunk Json)) := do
  let some f := (← doc.families.get).find? (fun span => span.first < line && line ≤ span.stop) | return none
  let header := f.header + 1
  let key := f.name?.elim (source ++ ":" ++ toString header) (source ++ "::" ++ ·)
  let declaration := Thunk.mk fun _ =>
    let start := doc.text.starts[f.header]!
    let stop := doc.text.starts[f.stop]?.getD doc.text.text.length
    let label := f.name?.elim ("kind",toJson "static for") (fun name => ("name",toJson name))
    Json.mkObj [label,("source",toJson source),("line",toJson header),
      ("declaration",toJson (doc.text.extractCharacters start stop))]
  return some (key,declaration)

private structure FrameSources where
  types : Frame.TypeNames
  labels : Std.HashMap String String
  scopes : Std.HashMap String (Thunk (Except String Frame.Callables))
  documents : Std.HashMap String (Thunk (Except String FrameDocument))

private structure FrameDescription where
  row : Json
  family? : Option (String × Thunk Json) := none

private def frameRow (s : FrameSources) (p : Core.Proc) (calls : Array String) (name : String)
    (selected : Bool) (authored? : Option (Frame.Callables × Frame.Callable)) : Except String FrameDescription := do
  let file := p.issuedIn.getD p.origin
  let mut row := Json.mkObj [("public",toJson (!p.isPrivate)),("source",toJson (s.labels.getD file file))]
  if selected then row := row.setObjVal! "calls" (toJson calls)
  let generated := (row.setObjVal! "kind" "generated").setObjVal! "body" "no single authored body"
  let some (scope,c) := authored? | return {row := generated}
  let sig := Driver.frameSignatureInfo scope p.sourceName c s.types
  let source := s.labels.getD sig.file sig.file
  row := row.mergeObj (Json.mkObj [("kind",toJson sig.kind),("source",toJson source),("line",toJson sig.line)])
  if c.logical then
    let params := sig.parameters.map fun p => [p.name,p.type,p.mode] ++ p.default?.toList.map toString
    row := row.mergeObj <| Json.mkObj [("parameters",toJson params),("success",toJson sig.success),
                                      ("failure",toJson sig.failure)]
  else row := row.setObjVal! "frame" (toJson sig.frame)
  if sig.kind == "foreign" then return {row := row.setObjVal! "body" "foreign declaration"}
  if p.isMethod then
    if let some member := c.frame.member then
      row := row.setObjVal! "interface" (toJson (s.types.getD member.protocol member.protocol))
      row := row.setObjVal! "method" (toJson member.name)
    return {row := row.setObjVal! "body" "implementation selected by concrete type arguments"}
  unless selected do return {row := row.setObjVal! "body" (toJson ("omitted; use --expand " ++ name))}
  if let some text := s.documents[sig.file]? then
    let doc ← text.get
    if let some span := doc.ranges[(sig.line,sig.column)]? then
      return {row := row.mergeObj <| Json.mkObj [
        ("header",toJson (doc.text.extractCharacters span.start span.body)),
        ("body",toJson (doc.text.extractCharacters span.body span.stop))]}
    if let some family ← doc.family? source sig.line then
      row := (row.setObjVal! "family" (toJson family.1)).setObjVal! "body" "generated body with unexpanded family source"
      return ⟨row,some family⟩
  return {row := row.setObjVal! "body" "no single authored body"}

structure ContextQuery where
  entry : String
  expand : Array String
  dependencies : Bool
  structured : Bool

private structure Member where
  decl : Core.Proc
  calls : Array String
  deriving Inhabited

/-- Show one signature for each direct callee, even when its body is omitted. -/
private def renderMembers (i : Input) (docs : FrameSources) (members : Std.HashMap String Member)
    (bodies : Std.HashSet String) : Except String (List (String × Json)) := do
  let mut selected := bodies
  for name in bodies do selected := selected.insertMany (members.get! name).calls
  let metadata := frameMetadata i docs.types false []
  -- Include named intermediates from visible bodies. Compiler-only
  -- carriers such as task observation tickets have no source label.
  let named := fun (slot : Core.Slot) =>
    let refs := Core.Declarations.typeReferences [slot.ty]
    !refs.isEmpty && refs.all docs.types.bindings.contains
  let mut used := []
  let mut rows := []
  let mut families : Std.HashMap String Json := {}
  for name in selected do
    let member := members.get! name
    let p := member.decl
    let body := bodies.contains name
    let scope? ← docs.scopes[p.issuedIn.getD p.origin]?.mapM (·.get)
    let authored? := scope?.bind fun env => env.own[p.sourceName]?.map (env,·)
    let rendered ← frameRow docs p member.calls name body authored?
    rows := (name,rendered.row) :: rows
    if let some (key,family) := rendered.family? then
      unless families.contains key do families := families.insert key family.get
    let locals := if body then p.locals.filter named else []
    let slots := Core.Declarations.typeReferences ((p.args ++ locals).map (·.ty))
    let aliases := authored?.elim [] fun (_,c) => (Driver.frameBindings c.typeParams c.frame metadata.aliases?).2
    used := slots ++ aliases ++ used
  let mut fields := [("functions",Json.mkObj rows),("omitted_functions",toJson (members.size - selected.size))]
  unless families.isEmpty do fields := ("families",Json.mkObj families.toList) :: fields
  return fields ++ metadata.fields none used

/-- Resolve each worker in its issuing file. Source-only requests still
    validate every selector, without opening bodies or rendering signatures. -/
def frameContext (i : Input) (files : CapturedSources) (q : ContextQuery) : Except String Json := do
  let path := i.root.file.get!
  let scope ← i.files.callScope path
  let labels := Std.HashMap.ofList (files.paths.toList.reverse.map fun p => (p.target,p.logical))
  let names := Std.HashMap.ofList <| i.checked.procs.map fun proc =>
    let p := proc.decl
    let file := p.issuedIn.getD p.origin
    (p.name,if file == path then p.sourceName else labels.getD file file ++ "::" ++ p.sourceName)
  let mut members : Std.HashMap String Member := {}
  for proc in i.checked.procs do
    let mut calls := #[]
    if q.structured then
      let targets := (← proc.callSites).map fun (target,_) => names.get! target
      calls := (Std.HashSet.ofList targets).toArray.qsort
    members := members.insert (names.get! proc.decl.name) ⟨proc.decl,calls⟩
  let selector := fun name =>
    if members.contains name || !scope.contains name then name else
      let worker := i.files.names[path]?.bind (·.procedures[name]?)
      names.getD (worker.getD name) name
  let entry := selector q.entry
  let roots := entry :: q.expand.toList.map selector
  for name in roots do
    unless members.contains name do
      return Json.mkObj [("selection_error",toJson s!"procedure does not exist: {name}")]
  let reply := fun fields =>
    let boundaries := Json.mkObj [("revision","source bytes only; compiler and libraries unbound"),
      ("core_admission","checked"),("calls","direct checked targets")]
    let desc := Json.mkObj ([("module",toJson i.name),("entry",toJson entry),("boundaries",boundaries)] ++ fields)
    Json.mkObj [("profile","frame"),("description",desc)]
  unless q.structured do return reply []

  let bodies ← if q.dependencies then do
      let found ← Analysis.Reachable.foldFromRoots roots id (fun n => .ok (members.get! n).calls.toList) (fun _ _ => ()) ()
      pure found.members
    else pure (Std.HashSet.ofList roots)
  let scopes := Std.HashMap.ofList <| i.files.texts.map fun (file,_) =>
    (file,Thunk.mk fun _ => if file == path then .ok scope else i.files.callScope file)
  let documents := files.texts.map fun file src => Thunk.mk fun _ => frameDocument file src
  let types := Driver.fileTypeNames i.files scope
  let docs : FrameSources := {labels,scopes,documents,types}
  let mut callers := #[]
  for (name,member) in members do
    if member.calls.contains entry then callers := callers.push name
  let fields ← renderMembers i docs members bodies
  return reply (("callers",toJson callers.qsort) :: fields)

end Vive.Surface.Authoring
