-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Reader
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Driver.Wire

/-! A repair query owns one captured file. Never bind imports, publish an
    interface or reuse declarations from a previous version of the file. -/
namespace Vive.Compiler.Package.Discovery
open Lean (Json toJson)
open Surface

structure Request where
  path : String
  source : String
  entry : Option String
  limit : Nat
  interfaceFile : Bool
  deriving Lean.FromJson

private def Request.problem (r : Request) (phase error : String) : Json := Id.run do
  let fields := [("file",toJson r.path),("phase",toJson phase)]
  let some d := Frame.LocatedMessage.forFile error r.path
    | return Json.mkObj (("message",toJson error) :: fields)
  let fields := ("line",toJson d.line) :: fields
  if let .token column := d.address then
    let message := Frame.LocatedMessage.render none d.line d.address d.reason
    if let some record := Surface.Driver.diagnostic? message then return record.mergeObj (Json.mkObj fields)
    return Json.mkObj (("column",toJson column) :: ("message",toJson d.reason) :: fields)
  return Json.mkObj (("message",toJson d.reason) :: fields)

private structure Scan where
  state : Source.Headers.State
  rows : Std.HashMap Nat Source.Rows.Row := {}
  errors : Array String := #[]
  failed : Std.HashSet Nat := {}

/-- A failed declaration contributes no bindings. Resume only at a header
    boundary recognized by the import reader, never inside a continued
    expression, instruction sequence, catalog or literal assembly block. -/
private def scan (ctx : Source.Headers.Context) (source : String) (sites : Frame.DeclarationSites) : Scan :=
  let step := fun (row : Source.Rows.HeaderRow) (s : Scan) =>
    let r := row.toRow
    match ctx.step r s.state with
    | .ok (state,skip) =>
      let rows := if state.headers.contains r.number then s.rows.insert r.number r else s.rows
      ({s with state,rows},skip)
    | .error error =>
      let section_ := (Source.Rows.Section.declarations.advance r.slice).1
      let (stop,_) := Source.Rows.seekBy source (fun next (region : Source.Rows.Section) =>
        let (region,header) := region.advance next.slice
        if header then none else some region) r.after section_
      let errors := if s.errors.size < 32 then s.errors.push error else s.errors
      ({s with errors,failed := s.failed.insert r.number},r.after.extent stop)
  let state := {ctx.initial with scope.calls.declarationSites? := some sites}
  Source.Rows.visit (m := Id) source step 0 0 {state}

private structure Candidate where
  name : String
  kind : String
  line : Nat
  column : Nat
  visible : Bool
  call : Option Frame.Callable := none

private def candidates (sites : Frame.DeclarationSites)
    (names : Source.LocalNames.Inventory) (failed : Std.HashSet Nat) : List Candidate := Id.run do
  let mut rows : List Candidate := []
  for (name,c) in sites.rows do
    let site := c.origin
    rows := {name,kind := "procedure",line := site.number,column := site.column,
             visible := site.words.head? != some "private",call := some c} :: rows
  -- Only a variant contributes both a type and codes at the same header.
  let mut nominalRows : Std.HashSet Nat := {}
  for (kind,items) in [("type",names.nominal),("signature",names.inputs),("codes",names.codes),("table",names.tables)] do
    for (name,visible,row) in items do
      unless sites.entry.all (· == name) do continue
      if failed.contains row.number || (kind == "codes" && nominalRows.contains row.number) then continue
      if kind == "type" && !names.codes.isEmpty then nominalRows := nominalRows.insert row.number
      rows := {name,kind,line := row.number,column := 1,visible} :: rows
  return rows.mergeSort fun a b => a.line < b.line || (a.line == b.line && a.name ≤ b.name)

/-- Lower only the selected body. Other bodies remain untouched, including
    those whose signatures the selected body calls. No Core check follows. -/
private def localBody (ctx : Source.Bodies.Context) (row : Source.Rows.Row)
    (header : Frame.Logical.Header) : Except String Unit := do
  let initial : Source.Bodies.State := {blocks := {result := {file := ctx.file}}}
  discard (ctx.logical row initial header)

private def Request.discover (r : Request) : Except String Json := do
  let source ← Source.Comments.read r.path r.source
  let preamble := Source.ImportHeader.read r.path source
  let imports := preamble.toOption.getD {}
  let file := some r.path
  let expansion ← Source.expandFrame file source
  let text := expansion.elim source (·.source)
  let bindings : Source.HeaderBindings := {}
  let ctx := Source.headerContext file false (expansion.elim bindings bindings.expanded)
  let parsed := scan ctx text {entry := r.entry,limit := r.limit}
  let sites := parsed.state.scope.calls.declarationSites?.get!
  let frame := {ctx.finish text parsed.state with expansion}
  let locate := fun e => expansion.elim e (·.locateError file e)
  let mut diagnostics := parsed.errors.map fun e => r.problem "header" (locate e)
  if let .error e := preamble then diagnostics := diagnostics.push (r.problem "import" e)
  if parsed.state.scope.physicalBody then
    diagnostics := diagnostics.push (r.problem "header" "Missing 'end' for a physical instruction body.")
  let incomplete := !diagnostics.isEmpty
  let mut blocked := incomplete || !imports.items.isEmpty
  let mut frame := frame
  if r.limit != 0 && !blocked && !frame.inferred.isEmpty then
    match frame.inferResults file {} with
    | .ok typed => frame := typed
    | .error e =>
      diagnostics := diagnostics.push (r.problem "inference" (locate e))
      blocked := true
  let calls := frame.scope.calls
  -- Inventory rows use authored coordinates. Do not mix these with
  -- failed rows in a generated expansion.
  let names := if incomplete && expansion.isSome then {} else imports.locals
  let selected := candidates sites names parsed.failed
  let body := Source.bodyContext file {} frame
  let mut declarations := #[]
  for item in selected.take r.limit do
    let mut fields : List (String × Json) := []
    let mut kind := item.kind
    let mut site := (item.line,item.column)
    if let some c := item.call then
      -- Inference updates the lookup index by name, but only the typed
      -- header at this row can refine this declaration's frame.
      let header := frame.headers[item.line]?
      let inferred := parsed.state.headers[item.line]?.any (·.needsResultType)
      let c := match header with
        | some h => if inferred && !h.needsResultType then {c with frame := h.frame} else c
        | none => c
      let line := expansion.elim c.origin (·.locate c.origin)
      site := (line.number,line.column)
      -- Do not infer lenders or advertise masks, effects, calls, or any
      -- checked requirements. Use the ordinary reader's declared roles.
      let info := Surface.Driver.frameSignatureInfo calls item.name c (lenders? := some {})
      kind := info.kind
      fields := {info with physical? := none,effects := []}.roles
      let mut status := "not-lowered"
      if let some h := header then
        if inferred then
          fields := ("result",toJson "requires-inference") :: fields.filter (·.1 != "success")
        if h.needsResultType then
          blocked := true
          status := "blocked"
        else if !r.interfaceFile && !h.instructions && info.kind != "foreign" then
          if incomplete || !imports.items.isEmpty || !frame.inferred.isEmpty then
            blocked := true
            status := "blocked"
          else
            match localBody body parsed.rows[item.line]! h with
            | .ok _ => status := "lowered-only"
            | .error e =>
              status := "diagnostic"
              diagnostics := diagnostics.push (r.problem "body" (locate e))
      fields := ("body",toJson status) :: fields
    let location := Json.mkObj [("file",toJson r.path),("line",toJson site.1),("column",toJson site.2)]
    declarations := declarations.push <| Json.mkObj <| [("name",toJson item.name),("kind",toJson kind),
      ("public",toJson item.visible),("status","unchecked"),("declaration",location)] ++ fields
  let dependencies := (imports.items.extract 0 32).map fun item => Json.mkObj [("name",toJson item.name),
    ("line",toJson item.line),("column",toJson item.column),("relative",toJson item.relative),
    ("status","unresolved")]
  let moreDeclarations := sites.overflow || selected.length > r.limit
  let truncated := parsed.failed.size > parsed.errors.size || imports.items.size > 32 || moreDeclarations
  let syntaxIssue := diagnostics.any fun d => Surface.Driver.string? d "code" == some "S_SYNTAX"
  return Json.mkObj [("declarations",toJson declarations),("diagnostics",toJson diagnostics),
    ("imports",toJson dependencies),("blocked",toJson blocked),("incomplete",toJson (incomplete || syntaxIssue)),
    ("truncated",toJson truncated),("moreDeclarations",toJson moreDeclarations)]

def Request.report (r : Request) : Json :=
  match r.discover with
  | .ok reply => reply
  | .error e => Json.mkObj [("declarations",.arr #[]),("diagnostics",.arr #[r.problem "source" e]),
      ("imports",.arr #[]),("blocked",toJson true),("incomplete",toJson true),("truncated",toJson false),
      ("moreDeclarations",toJson false)]

end Vive.Compiler.Package.Discovery
