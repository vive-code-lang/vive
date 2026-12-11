-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index
import Vive.Surface.CoreRejection
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Frame.Arguments.Groups
import Vive.Surface.Frame.CallRole
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Driver.ScalarSignature

namespace Vive.Editor

open Lean (Json toJson)
open Lean.Lsp (Position Range SymbolKind)
open Surface (Decl Token UnitSource)

private def presentSignature (s : Surface.Driver.SignatureInfo) : Presentation := Id.run do
  let params := if s.typeParams.isEmpty then "" else
    let names := String.intercalate "," s.typeParams
    if s.kind == "function" then "[" ++ names ++ "]" else "<" ++ names ++ ">"
  let name := s.name ++ params
  let names := String.intercalate ", "
  unless s.kind == "logical" do
    if let some frame := s.frame then
      let detail := s!"{name}({names frame.entry}) ok({names frame.ok}) err({names frame.err})"
      return {detail,parameters := frame.entry.toArray}
  let implicit := if s.kind == "logical" then "read" else "val"
  let args := s.parameters.map fun p =>
    let mode := if p.mode == implicit then "" else if p.mode == "read" then "view " else p.mode ++ " "
    mode ++ p.name ++ ": " ++ p.type ++ (p.default?.map (fun n => " = " ++ toString n)).getD ""
  let effects := if s.effects.isEmpty then "" else " !{" ++ names s.effects ++ "}"
  let outcome := fun arrow (slots : List (String × String)) =>
    if slots.isEmpty then "" else arrow ++ names (slots.map fun (n,ty) =>
      if s.kind == "logical" && !n.isEmpty then n ++ ": " ++ ty else ty)
  let detail := name ++ "(" ++ names args ++ ")" ++ outcome " -> " s.success ++ outcome " ! " s.failure ++ effects
  return {detail,parameters := args.toArray}

def Symbol.signature (s : Symbol) (info : Thunk Surface.Driver.SignatureInfo) : Symbol :=
  {s with presentation := presentSignature info.get}

private structure ArgumentSites where
  cursor : Surface.Cursor
  args : Array (Position × Surface.Expr)

open Surface in
private def Document.argumentSites? (d : Document) (p : Position) (site : OpenCall) : Option ArgumentSites := do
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
  return ⟨cursor,args⟩

private def ArgumentSites.labels (a : ArgumentSites) : List String :=
  a.args.toList.filterMap fun (_,arg) => (Surface.Frame.namedArgument? arg).map (·.1.text)

/-- Tested methods bind destinations at the end of the written arguments.
    Omitted live defaults do not shift these positions. -/
private def ArgumentSites.destination? (a : ArgumentSites) (c : Surface.Frame.Callable) (p : Position) :
    Option String := do
  let (inputs,outputs) ← (c.testedInputs (a.args.map Prod.snd)).toOption
  let places := a.args.extract inputs.size a.args.size
  for (start,arg) in places.reverse, (key,_) in outputs.reverse do
    if start ≤ p then
      return ((Surface.Frame.namedArgument? arg).map (·.1.text)).getD key
  none

private def Index.inputGroupsAt (i : Index) (p : Position) : Source.InputGroups := Id.run do
  for (name,s) in i.globals do
    unless s.kind == .function && contains s.range p && s.location.any (·.uri == i.doc.uri) do continue
    if let some inputs := (i.calls.find? name).bind (·.frame.logical) then return inputs.inputGroups
  return {}

open Surface in
/-- Track the selected operand through source-group and range expansion.
    A group can cover several formals. Highlight the first it supplies. -/
private def ArgumentSites.parameter? (a : ArgumentSites) (i : Index) (p : Position) (site : OpenCall)
    (fields : List Source.Formal) (target : Option Source.LogicalCall) (physical : Bool) : Option Nat := do
  let (_,active) ← a.args.findRev? fun pair => pair.1 ≤ p
  let mark := fun (e : Expr) => (e.site.key == active.site.key,e)
  let args := a.args.toList.map fun (_,e) => mark e
  let args := if args.any (fun arg => Frame.operandRange? arg.2 matches some (.fields ..)) then
      let expanded := Frame.groupArguments (i.inputGroupsAt p) target args fields Prod.snd
        (fun (selected,_) e => (selected,e)) (fun e _ => mark e) (·.name) (fun _ _ => "") (fun _ => none)
        (completeFrame := physical)
      expanded.toOption.getD args
    else args
  let (_,active) ← args.find? Prod.fst
  let names := Frame.inputLabels target
  let key := fun (f : Source.Formal) => Frame.inputLabel names f.name
  if let some (label,_) := Frame.namedArgument? active then
    return ← fields.findIdx? (fun f => key f == label.text)
  if !(Frame.argumentForm args Prod.snd matches .forwarded) then return ← args.findIdx? Prod.fst
  let named := fun (arg : Bool × Expr) => (Frame.namedArgument? arg.2).map fun (t,_) => (t,arg)
  let expand := Frame.namedRange site.paren args fields (fun arg => Frame.rangeArgument arg.2) named
    fun gap omitted labels => Frame.placeOverrides omitted labels key (fun _ => pure gap)
  let (mapped,_) ← (expand.finish {cursor := a.cursor,signature := default,file := none}).toOption
  mapped.findIdx? Prod.fst

def Index.signatureHelp (i : Index) (p : Position) (previous : Option Index) : Option Json := do
  let site ← i.doc.openCall p
  let (name,sym) ← i.resolveCall? site.callee site.name <|> previous.bind (·.resolveCall? site.callee site.name)
  let mut s := sym
  let mut active := site.argument
  let checked := if i.error.isSome then previous.getD i else i
  let calls := checked.calls
  let receiver := name != site.name
  let key := s.callKey site.name name
  if let some c := calls.find? key then
    let sites := i.doc.argumentSites? p site
    let physical := site.explicit || sites.any (fun a => c.namesDestination a.labels)
    if physical then
      let info := Surface.Driver.frameSignatureInfo calls name c i.typeNames
      s := s.signature (.pure {info with kind := "physical"})
    let fields := if physical then c.frame.formals else c.inputs
    if fields.length == s.parameters.size then
      let written := if receiver then c.inputs.drop 1 ++ fields.filter (!·.live) else fields
      active := (sites.bind (·.parameter? checked p site written c.frame.logical physical)).getD active
      if receiver then
        let destination := if physical then sites.bind (·.destination? c p) else none
        let place := destination <|> written[active]?.map (·.name)
        let index := place.bind fun key => fields.findIdx? (·.name == key)
        active := index.getD (active + 1)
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

def Index.valueSpelling (index : Index) : Surface.Ty → String :=
  let names := index.typeNames
  let origin? := index.typeOrigin?
  Surface.Driver.valueTypeSpelling fun n => names[n]? <|> origin? n

def Index.scalarLocals (index : Index) (functions : Array Surface.CheckedFunction) : Index := Id.run do
  let d := index.doc
  let display := index.valueSpelling
  let ends := blockEnds d
  let mut idx := index
  for f in functions do
    let stop := d.stop f.decl.span.2
    for ((line,col),origin) in f.origins do
      -- Frame and host getter signatures place synthetic formals at the
      -- callable's name site, which may belong to an imported document.
      if line == 0 || origin.toSite.key == f.decl.name.toSite.key then continue
      let some ty := f.bindings[(line,col)]? | continue
      let s := d.symbol origin .variable (origin.text ++ ": " ++ display ty)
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
    let cause := (Surface.CoreRejection.read? e.toString).bind fun j => (j.getObjValAs? String "message").toOption
    return {idx with error := some (cause.getD e.toString)}

end Vive.Editor
