-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Surface
import Vive.Surface.Driver.FrameSignature
import Vive.Compiler.Load
import Vive.Core.DebugInfo

namespace Vive.Editor

open Lean.Lsp (Position Range)
open Surface (Token)

/-- Frames have procedure-local places. The line-oriented and braced
    frontends both retain the declaration site and spellings of slots. -/
def Index.frameSlots (index : Index) (p : Core.Proc) (bounds : Range) : Index := Id.run do
  let doc := index.doc
  let mut first : Std.HashMap String Token := {}
  for line in [bounds.start.line:bounds.end.line+1] do
    for t in doc.row (line+1) do
      if contains bounds (doc.start t) && !first.contains t.text then first := first.insert t.text t
  let mut idx := index
  for s in p.slots do
    let named := s.location.bind fun loc => do
      let (_,line) ← Core.sourceLine? loc
      let t ← doc.findName s.name line 1
      guard (contains bounds (doc.start t))
      return t
    let some t := named <|> first[s.name]? | continue
    let sym := doc.symbol t .variable (s.name ++ ": " ++ Surface.Frame.TypeNames.resolve idx.typeNames s.ty.spelling)
    idx := idx.bind {sym with typeName := recordName s.ty} bounds
  for n in p.params do
    if let some t := first[n]? then idx := idx.bind (doc.symbol t .typeParameter n) bounds
  for (label,_) in p.labels do
    let some t := first[label]? | continue
    let labels := doc.rows.extract bounds.start.line (bounds.end.line+1)
    let decl := labels.findSome? fun row => do
      let head ← row[0]?
      guard (head.text == label && (row[1]?).any (·.text == ":"))
      return head
    idx := idx.bind (doc.symbol (decl.getD t) .constant (label ++ ":")) bounds
  return idx

private def fieldTokens (doc : Document) (name : Token) : Std.HashMap String Token := Id.run do
  let mut targets := {}
  let mut braced := false
  let indent := (doc.row name.line)[0]?.elim 0 (·.column)
  for l in [name.line:doc.rows.size+1] do
    let row := doc.row l
    if !braced && l > name.line && row[0]?.any (·.column ≤ indent) then break
    for t in row do
      if l == name.line && t.column ≤ name.column then continue
      if t.text == "{" then braced := true
      if t.text == "}" then return targets
      if !targets.contains t.text then targets := targets.insert t.text t
  return targets

private def packedDetail (key : String) (f : Core.PackedField) : String :=
  let layout := Surface.Frame.PackedLayout.ofFormat f.format
  let (access,offset) := match f.offset with
    | some byte => (key,toString byte)
    | none => (key ++ "[i]",s!"{layout.bytes} * i")
  s!"{access} → {layout.valueType} ({f.format.spelling} at byte {offset})"

/-- A generated alias can have an authored name such as `LE{width}`. -/
private def aliasSite? (doc : Document) (header : Source.Line) : Option (Token × Token) := do
  let row := doc.row header.number
  let start ← row.findIdx? (fun t => t.column >= header.column && t.text == "type")
  let stop ← row.findIdx? (fun t => t.column >= header.column && t.text == "=")
  guard (start + 1 < stop)
  return (← row[start + 1]?, ← row[stop - 1]?)

private def Index.addLayout (idx : Index) (key : String) (s : Symbol) : Index :=
  {idx with fields := idx.fields.insert "bytes" ((idx.fields.getD "bytes" {}).insert key s)}

private def packetSymbols (doc : Document) (name : Token) (entries : Core.PackedFields) : Symbols := Id.run do
  let tokens := fieldTokens doc name
  let mut fields := {}
  for (key,f) in entries do
    let some t := tokens[key]? | continue
    let detail := packedDetail (name.text ++ "." ++ key) f
    fields := fields.insert key (doc.symbol t .field detail)
  return fields

def Index.frameTypes (index : Index) (docs : Std.HashMap String Document)
    (units : List Source.Module) (types : List Core.Record) (origin : String) : Index := Id.run do
  let mut idx := index
  let records := Std.HashMap.ofList (types.map fun r => (r.name,r))
  for unit in units do
    for d in unit.declarations do
      let (_,_,words) := Source.recordModifiers d.header.words
      let kind :: n :: _ := words | continue
      unless ["type","record","resource","variant","opaque","host","frame"].contains kind do continue
      let some doc := docs[d.header.file.getD ""]? | continue
      let name := Source.Targets.name n
      let visible := idx.typeNames.getD name name
      let sourceName := (visible.splitOn ".").getLast!
      let layout := if kind == "type" && visible == sourceName && idx.calls.nominals.getD visible visible == name
        then idx.calls.byteSelection? .bytes visible else none
      if let some (.member f) := layout then
        let some ts := aliasSite? doc d.header | continue
        let s := doc.symbolAt visible ts .struct (String.intercalate " " d.header.words)
        unless idx.globals.contains visible do idx := idx.add visible s
        idx := idx.addLayout visible {s with kind := .field, detail := packedDetail visible f, typeName := "bytes"}
        continue
      let some t := doc.findName sourceName d.header.number d.header.column | continue
      if let "type" :: _ :: "packed" :: cells := words then
        let .ok (id,entries) := Core.packedDeclaration n cells | continue
        let label := String.intercalate " " ("packed" :: visible :: cells)
        let s := {doc.symbol t .struct label with typeName := id.val}
        unless idx.globals.contains visible do idx := idx.add visible s
        let members := packetSymbols doc t entries
        let locals := if doc.path != index.doc.path then idx.locals else
          members.fold (fun bs _ field => bs.push ⟨field,field.range⟩) idx.locals
        idx := {idx with fields := idx.fields.insert id.val members,locals}
        if let some (.layout (some (.packet selected))) := layout then
          if selected == id then idx := idx.addLayout visible s
        continue
      unless idx.globals.contains visible do
        let s := doc.symbol t .struct (String.intercalate " " d.header.words)
        idx := idx.add visible s
      let some r := records[name]? | continue
      let tokens := fieldTokens doc t
      let mut fields := {}
      for f in r.fields do
        unless r.canReadFieldAt ⟨origin,some origin⟩ f.name do continue
        let some t := tokens[f.name]? | continue
        let sym := doc.symbol t .field (f.name ++ ": " ++ Surface.Frame.TypeNames.resolve idx.typeNames f.ty.spelling)
        fields := fields.insert f.name {sym with typeName := recordName f.ty}
      idx := {idx with fields := idx.fields.insert name fields}
  return idx

def Index.headers (idx : Index) (docs : Std.HashMap String Document)
    (sigs : Array Surface.Driver.SignatureInfo) := Id.run do
  let mut idx := idx
  for s in sigs do
    let some doc := docs[s.file]? | continue
    let point := (Surface.Site.atPosition s.line s.column).token ""
    let ts := (doc.findProcedure s.name s.line s.column).getD (point,point)
    idx := idx.add s.name ((doc.symbolAt s.name ts .function "").signature s)
  return idx

def Index.frames (index : Index) (procs : List Core.Proc) : Index := Id.run do
  let doc := index.doc
  let own := procs.filterMap fun p => do
    let s ← index.globals[p.sourceName]?
    guard (s.location.any (·.uri == doc.uri))
    return (p,s)
  let mut idx := index
  let mut stop := doc.map.utf8PosToLspPos doc.map.source.endPos
  for (p,s) in own.mergeSort (fun a b => b.2.range.start < a.2.range.start) do
    let bounds := {s.range with «end» := stop}
    unless idx.bodies.contains p.sourceName do
      idx := (idx.add p.sourceName {s with range := bounds}).frameSlots p bounds
    stop := s.range.start
  return idx

def physical (doc : Document) (files : Std.HashMap String String)
    (graph : Option Surface.ModuleGraph := none) : IO Index := do
  let (frames,values) ← if let some graph := graph then do
    let (_,places,values) ← IO.ofExcept (Source.frameGraph graph)
    pure (Std.HashMap.ofList [(doc.path,places)],values)
    else pure ({},none)
  let input ← Source.loadRoots [doc.path] files.toList (frames := frames)
  let docs := Std.HashMap.ofList (input.sourceTexts.map fun (path,src) =>
    (path,if path == doc.path then doc else Document.parse path src))
  let idx : Index := {doc, files := Std.HashMap.ofList (input.sourcePaths.toList.map fun path => (path,path))}
  let calls ← IO.ofExcept (input.callScope doc.path)
  let infos := calls.toList.toArray.map fun (name,c) => Surface.Driver.frameSignatureInfo calls name c
  let idx := {idx with calls}.headers docs infos
  let idx := values.elim idx idx.frameValues
  let units ← match input.modules with
    | .error e => return {idx with error := some e}
    | .ok modules => pure modules
  let declarations := Frontend.declarations units
  match declarations with
  | .error e => return {idx with error := some e}
  | .ok decls =>
    let idx := idx.frameTypes docs units decls.program.records doc.path
    match Core.check decls.program with
    | .error e => return {idx.frames decls.program.procs with error := some e}
    | .ok checked => return idx.frames (checked.procs.map (·.decl))

end Vive.Editor
