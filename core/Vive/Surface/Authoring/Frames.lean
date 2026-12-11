-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Callees
import Vive.Surface.Authoring.Definition
import Vive.Surface.Authoring.Query
import Vive.Surface.Driver.FrameInput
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
  let input := Source.Comments.templateRows src
  let lines := input.1
  let hidden := Source.Comments.templateMask input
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
  values : Thunk (Except String Ranges) := Thunk.pure (.ok {})
  families : Thunk (Except String (Array FamilyRange)) := Thunk.pure (.ok #[])

private def FrameDocument.range? (doc : FrameDocument) (site : Nat × Nat) : Except String (Option Definition) := do
  if let some r := doc.ranges[site]? then return some r
  return (← doc.values.get)[site]?

private def frameDocument (path src : String) : Except String FrameDocument := do
  let doc := Document.ofString src
  let mut rows := Array.replicate doc.starts.size #[]
  for t in ← lexFrame path src 1 do
    unless t.text == "<eof>" do rows := rows.modify (t.line-1) (·.push t)
  unless Preamble.present src do
    let families := Thunk.mk fun _ => familyRanges path src
    return {text := doc,ranges := doc.lineRanges rows,families}
  -- A frame-only caller can import lowered value functions. Their
  -- original headers and bodies come from the value parser.
  let values := Thunk.mk fun _ => do
    let (parsed,_) ← readGraphUnit path src path
    let mut ranges : Ranges := {}
    for d in parsed.declarations do
      if d.bodySpan.isSome then ranges := ranges.insert d.name.toSite.key (doc.valueRange d)
    return ranges
  return {text := doc,ranges := doc.frameRanges rows,values}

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

private def frameRow (s : FrameSources) (p : Core.Proc) (calls : Array String) (name : String)
    (selected : Bool) : Except String FrameDescription := do
  let file := p.issuedIn.getD p.origin
  let mut row := Json.mkObj [("public",toJson (!p.isPrivate)),("source",toJson (s.labels.getD file file))]
  if selected then row := row.setObjVal! "calls" (toJson calls)
  let generated := (row.setObjVal! "kind" "generated").setObjVal! "body" "no single authored body"
  let some env := s.scopes[file]? | return {row := generated}
  let scope ← env.get
  let some c := scope.own[p.sourceName]? | return {row := generated}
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
    if let some span ← doc.range? (sig.line,sig.column) then
      return {row := row.mergeObj <| Json.mkObj [
        ("header",toJson (doc.text.extractCharacters span.start span.body)),
        ("body",toJson (doc.text.extractCharacters span.body span.stop))]}
    if let some family ← doc.family? source sig.line then
      row := (row.setObjVal! "family" (toJson family.1)).setObjVal! "body" "generated body with unexpanded family source"
      return ⟨row,some family⟩
  return {row := row.setObjVal! "body" "no single authored body"}

/-- Keep value identities through physical lowering. Other procedures belong
    to their issuing file, which can have private names shared with a peer. -/
def checkedFrames (i : Input) (files : CapturedSources) (structured : Bool) : Except String CheckedFrames := do
  let path := i.root.file.get!
  let scope ← i.files.callScope path
  let labels := Std.HashMap.ofList (files.capture.logicalFiles.toList.reverse.map fun (name,path) => (path,name))
  let qualified := fun key name => if key == path then name else labels.getD key key ++ "::" ++ name
  let mut values : Std.HashMap (String × String) String := {}
  let mut projections := []
  if let some p := i.values? then
    for f in p.checked.functions do
      let name := f.decl.name.text
      let origin := p.linked.origins.get! name
      if f.decl.value matches .function {body := .framed ..,..} then
        projections := (name,origin)::projections
      else
        let authored := (f.templateOrigin.map (·.declaration)).getD name
        values := values.insert (origin.path,origin.name) authored
  let mut names : Std.HashMap String String := {}
  let mut aliases : Std.HashMap String String := {}
  let mut frames := #[]
  for q in i.checked.procs do
    let p := q.decl
    let file := p.issuedIn.getD p.origin
    -- A copied value worker belongs to the importing unit physically.
    -- Its header keeps the original file and its procedure keeps the spelling.
    let source := (scope.own[p.name]?.bind (·.origin.file)).getD file
    if let some value := values[(source,p.sourceName)]? then
      names := names.insert p.name value
      aliases := aliases.insert (qualified source p.sourceName) value
    else
      names := names.insert p.name (qualified file p.sourceName)
      frames := frames.push q
  let resolve := fun file name =>
    let worker := i.files.names[file]?.bind (·.procedures[name]?)
    names.getD (worker.getD name) (qualified file name)
  for (name,origin) in projections do
    aliases := aliases.insert name (resolve origin.path origin.name)
  let docs := Thunk.mk fun _ =>
    let scopes := Std.HashMap.ofList <| i.files.texts.map fun (file,_) =>
      (file,Thunk.mk fun _ => if file == path then .ok scope else i.files.callScope file)
    let documents := files.texts.map fun file src => Thunk.mk fun _ => frameDocument file src
    ({labels,scopes,documents,types := Driver.fileTypeNames i.files scope} : FrameSources)
  let mut members : Std.HashMap String FrameMember := {}
  for q in frames do
    let name := names.get! q.decl.name
    let mut calls := #[]
    if structured then
      let edges ← q.callSites
      let targets := edges.map fun (target,_) => names.get! target
      calls := (Std.HashSet.ofList targets).toArray.qsort
    let render := fun selected => frameRow docs.get q.decl calls name selected
    members := members.insert name ⟨calls,render⟩
  let selector := fun name =>
    if let some spelling := aliases[name]? then spelling
    else if members.contains name || !scope.contains name then name
    else resolve path name
  return ⟨members,selector⟩

end Vive.Surface.Authoring
