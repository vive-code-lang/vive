-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Driver.ScalarSignature

namespace Vive.Editor

open Lean (Json toJson)
open Lean.Lsp (Position Range SymbolKind)
open Surface (Decl Token UnitSource)

private def argumentLabels (s : Surface.Driver.SignatureInfo) : List String :=
  if let some frame := s.frame then frame.entry else
    let implicit := if s.kind == "logical" then "read" else "val"
    s.parameters.map fun p =>
      let mode := if p.mode == implicit then "" else if p.mode == "read" then "view " else p.mode ++ " "
      mode ++ p.name ++ ": " ++ p.type ++ (p.default?.map (fun n => " = " ++ toString n)).getD ""

def signatureText (s : Surface.Driver.SignatureInfo) : String := Id.run do
  let params := if s.typeParams.isEmpty then "" else
    let names := String.intercalate "," s.typeParams
    if s.kind == "function" then "[" ++ names ++ "]" else "<" ++ names ++ ">"
  let name := s.name ++ params
  let names := String.intercalate ", "
  if let some frame := s.frame then
    return s!"{name}({names frame.entry}) ok({names frame.ok}) err({names frame.err})"
  let args := argumentLabels s
  let effects := if s.effects.isEmpty then "" else " !{" ++ names s.effects ++ "}"
  let outcome := fun arrow (slots : List (String × String)) =>
    if slots.isEmpty then "" else arrow ++ names (slots.map fun (n,ty) =>
      if s.kind == "logical" && !n.isEmpty then n ++ ": " ++ ty else ty)
  return name ++ "(" ++ names args ++ ")" ++ outcome " -> " s.success ++ outcome " ! " s.failure ++ effects

def Symbol.signature (s : Symbol) (sig : Surface.Driver.SignatureInfo) : Symbol :=
  let shown := if sig.kind == "logical" then {sig with frame := none} else sig
  {s with detail := signatureText shown, parameters := (argumentLabels shown).toArray}

open Surface in
/-- Preserve source positions through the same group and range expansion as a
    call. A forwarded operand can cover several formals. Highlight the first. -/
private def Document.parameter? (d : Document) (p : Position) (site : OpenCall)
    (fields : List Source.Formal) : Option Nat := do
  let head := Identifier.short site.name
  let mut raw := #[site.paren.toSite.token head, site.paren]
  let mut depth := 0
  for l in [site.paren.line:p.line+2] do
    for t in d.row l do
      if l == site.paren.line && t.column ≤ site.paren.column then continue
      if t.text == ")" then
        if depth == 0 then break
        depth := depth - 1
      if t.text == "(" then depth := depth + 1
      raw := raw.push t
  -- Incomplete calls still have an active argument after a comma or label.
  let last := raw.back!
  let end_ := Site.atPosition last.line (last.column + last.text.length)
  if last.text == "," || last.text == ":" then raw := raw.push (end_.token "0")
  raw := (raw.push (end_.token ")")).push (end_.token "<eof>")
  let tokens := Frame.Logical.markedInputs raw
  let cursor : Surface.Cursor := {path := d.path,tokens,pos := 2,logicalFrame := true}
  let read : Surface.Parse (Position × Surface.Expr) := do
    let sep := tokens[(← get).pos-1]!
    let t ← Surface.peek
    let start := if sep.toSite.key == t.toSite.key then d.start t else d.stop sep
    return (start,← Surface.Parser.argument true)
  let (args,_) ← ((Surface.Parser.arguments read).finish cursor).toOption
  let (point,active) ← args.findRev? fun pair => pair.1 ≤ p
  if let some (label,_) := Frame.namedArgument? active then
    return ← fields.findIdx? (·.name == label.text)
  let named := fun (arg : Position × Surface.Expr) => (Frame.namedArgument? arg.2).map fun (t,_) => (t,arg)
  let expand := Frame.namedRange site.paren args.toList fields (fun arg => Frame.rangeArgument arg.2) named
    fun gap omitted labels => Frame.placeOverrides omitted labels (·.name) (fun _ => pure gap)
  let (mapped,_) ← (expand.finish {cursor,signature := default,file := none}).toOption
  mapped.findIdx? (·.1 == point)

def Index.signatureHelp (i : Index) (p : Position) (previous : Option Index) : Option Json := do
  let site ← i.doc.openCall p
  let at_ := i.doc.start site.callee
  let mut s ← i.callee? at_ site.name <|> previous.bind (·.callee? at_ site.name)
  let mut active := site.argument
  let calls := if i.error.isSome then (previous.getD i).calls else i.calls
  let key := if s.name == site.name then s.target else site.name
  if let some c := calls.find? key then
    if site.explicit then
      let info := Surface.Driver.frameSignatureInfo calls site.name c i.typeNames
      s := s.signature {info with kind := "physical"}
      if c.frame.formals.length == c.frame.entry.length then
        active := (i.doc.parameter? p site c.frame.formals).getD active
    else if c.logical then
      active := (i.doc.parameter? p site c.inputs).getD active
  let params := s.parameters.map fun item => Json.mkObj [("label",toJson item)]
  let sig := Json.mkObj [("label",toJson s.detail),("parameters",toJson params)]
  return Json.mkObj [("signatures",toJson #[sig]),("activeSignature",toJson 0),
    ("activeParameter",toJson (min active (params.size-1)))]

def Index.noteBody (idx : Index) (raw : Decl) : Index :=
  if raw.value matches .function {body := .statements ..,..} | .implements .. then
    if let some span := raw.bodySpan then
      {idx with bodies := idx.bodies.insert raw.name.text (idx.doc.span span)}
    else idx
  else idx

def declarationSite (d : Document) (raw : Decl) : Token × Token :=
  if raw.value matches .function {body := .framed ..,..} then
    (d.afterProc? raw.name.text raw.name.line raw.name.column).getD (raw.name,raw.name)
  else (raw.name,raw.name)

def declaration (d : Document) (raw : Decl) : Symbol :=
  let kind : SymbolKind := match raw.value with
    | .domain .. => .number | .sum .. => .enum | .record .. | .resource .. => .struct | _ => .function
  let stop := match raw.bodySpan with
    | some (first,_) => d.start first
    | none => d.stop raw.span.2
  let header := d.map.source.extract (Document.offset d.map (d.start raw.span.1)) (Document.offset d.map stop)
  {d.symbolAt raw.name.text (declarationSite d raw) kind header.trim with range := d.span raw.span}

/-- Use the frontend's declaration scope. Imported private names never enter
    completion, even if their implementation is reachable. -/
def surfaceHeader (doc : Document) (graph : Surface.ModuleGraph) : Index := Id.run do
  let scope := Surface.Resolve.Names.collect graph
  let root := scope.modules[graph.root]!
  let mut idx : Index := {doc,files := Std.HashMap.ofList graph.logicalFiles.toList}
  let imports := root.unit.parsed.imports.toList.map fun i => (i.alias.text,i.path)
  for (qualifier,site) in ("",root.unit.parsed.name) :: imports do
    let mod := site.text
    let m := scope.modules[mod]!
    let d := if m.unit.path == doc.path then doc else Document.parse m.unit.path m.unit.source
    let pre := if qualifier.isEmpty then "" else qualifier ++ "."
    let moduleSym := d.moduleSymbol m.unit.parsed.name
    -- The module name is written at the header or import path. Only
    -- the imported qualifier remains in scope throughout the file.
    idx := idx.bind moduleSym (doc.span (site,site))
    idx := idx.qualifier qualifier (some moduleSym)
    for (name,raw) in m.declarations do
      unless qualifier.isEmpty || raw.isPublic do continue
      if qualifier.isEmpty then idx := idx.noteBody raw
      let sym := declaration d raw
      idx := idx.add (pre ++ name) sym
      if let .record fs := raw.value then
        let mut fields := {}
        for (field,ty) in fs do
          let s := d.symbol field .field (field.text ++ ": " ++ ty.spelling)
          let ty := if let .named t := ty then
            ((Surface.Resolve.typeName scope m t).toOption.map (·.text)).getD ty.spelling
            else ty.spelling
          fields := fields.insert field.text {s with typeName := ty}
        idx := {idx with fields := idx.fields.insert (scope.canonical mod name true) fields}
  return idx

/-- Close suggestions at the end of their lexical block. Definition and
    hover for shadowed variables come from the solver's exact use sites. -/
private def blockEnds (doc : Document) : Surface.SiteMap Position := Id.run do
  let mut ends := {}
  let mut stack := []
  for row in doc.rows.reverse do
    for t in row.reverse do
      if t.text == "}" then stack := doc.start t :: stack
      else if t.text == "{" then stack := stack.drop 1
      else if let head :: _ := stack then ends := ends.insert t.toSite.key head
  return ends

def Index.scalarLocals (index : Index) (functions : Array Surface.CheckedFunction) : Index := Id.run do
  let d := index.doc
  let ends := blockEnds d
  let mut idx := index
  for f in functions do
    let stop := d.stop f.decl.span.2
    for ((line,col),origin) in f.origins do
      -- Frame and host getter signatures place synthetic formals at the
      -- callable's name site, which may belong to an imported document.
      if line == 0 || origin.toSite.key == f.decl.name.toSite.key then continue
      let some ty := f.bindings[(line,col)]? | continue
      let s := d.symbol origin .variable (origin.text ++ ": " ++ idx.typeNames.getD ty.spelling ty.spelling)
      let s := {s with typeName := ty.spelling}
      idx := {idx with uses := idx.uses.insert (d.pos line col) s}
      if (line,col) == origin.toSite.key then
        idx := idx.bind s ⟨d.start origin,ends.getD origin.toSite.key stop⟩
  return {idx with locals := idx.locals.qsort (·.scope.start < ·.scope.start)}

def Index.scalarMembers (index : Index) (p : Surface.Program) : Index := Id.run do
  let mut idx := index
  for s in Surface.Driver.scalarSignatureInfos p do
    if let some n := idx.globals[s.name]? then
      idx := idx.add s.name (n.signature s)
  let root := p.graph.modules[0]!
  return idx.scalarLocals (p.checked.functions.filter (·.path == root.label))

def Index.frameValues (idx : Index) (frontend : Surface.Frontend) : Index := Id.run do
  let values := (surfaceHeader idx.doc frontend.graph).scalarMembers {toFrontend := frontend}
  let mut globals := idx.globals
  for (name,sym) in values.globals do
    if values.bodies.contains name || !globals.contains name then globals := globals.insert name sym
  return {idx with
    globals, bodies := values.bodies, fields := idx.fields.insertMany values.fields
    locals := idx.locals ++ values.locals, uses := idx.uses.insertMany values.uses}

structure ValueProvider where
  library? : Option _root_.System.FilePath
  session : Core.Declarations.Session

def ValueProvider.admit (p : ValueProvider) (graph : Surface.ModuleGraph)
    (files : Std.HashMap String String) : IO Surface.Program :=
  Surface.Program.ofGraph graph {providers := p.library?.toList, providerBuffers := files} (some p.session)

def surface (d : Document) (graph : Surface.ModuleGraph) (provider : ValueProvider)
    (files : Std.HashMap String String) : IO Index := do
  let idx := surfaceHeader d graph
  try
    let p ← provider.admit graph files
    let checked := idx.scalarMembers p
    return {checked with files := p.providerPaths.foldl (fun m path => m.insert path path) checked.files}
  catch e =>
    -- A provider rejection wraps Core's original file and line for the CLI.
    let cause := (Surface.Provider.rejection? e.toString).bind fun j => (j.getObjValAs? String "message").toOption
    return {idx with error := some (cause.getD e.toString)}

end Vive.Editor
