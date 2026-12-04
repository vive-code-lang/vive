-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index
import Vive.Surface.Driver.ScalarSignature

namespace Vive.Editor

open Lean.Lsp (Position Range SymbolKind)
open Surface (Decl Token UnitSource)

private def argumentLabels (s : Surface.Driver.SignatureInfo) : List String :=
  if let some frame := s.frame then frame.entry else s.parameters.map fun (n,ty,mode) =>
    (if mode == "val" then "" else mode ++ " ") ++ n ++ ": " ++ ty

def signatureText (s : Surface.Driver.SignatureInfo) : String := Id.run do
  let params := if s.typeParams.isEmpty then "" else "<" ++ String.intercalate "," s.typeParams ++ ">"
  let name := s.name ++ params
  let names := String.intercalate ", "
  if let some frame := s.frame then
    return s!"{name}({names frame.entry}) ok({names frame.ok}) err({names frame.err})"
  let args := argumentLabels s
  let effects := if s.effects.isEmpty then "" else " uses " ++ names s.effects
  return name ++ "(" ++ names args ++ ") -> " ++ names (s.success.map Prod.snd) ++ effects

def Symbol.signature (s : Symbol) (sig : Surface.Driver.SignatureInfo) : Symbol :=
  {s with detail := signatureText sig, parameters := (argumentLabels sig).toArray}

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
  for (qualifier,mod) in ("",graph.root) :: root.imports.toList do
    let m := scope.modules[mod]!
    let d := if m.unit.path == doc.path then doc else Document.parse m.unit.path m.unit.source
    let pre := if qualifier.isEmpty then "" else qualifier ++ "."
    let modName := m.unit.parsed.name
    let moduleSym := d.symbol modName .module ("module " ++ modName.text)
    if !qualifier.isEmpty then idx := idx.add qualifier moduleSym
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

def surface (d : Document) (graph : Surface.ModuleGraph)
    (provider : Option _root_.System.FilePath) : IO Index := do
  let idx := surfaceHeader d graph
  try return idx.scalarMembers (← Surface.Program.ofGraph graph {provider})
  catch e => return {idx with error := some e.toString}

end Vive.Editor
