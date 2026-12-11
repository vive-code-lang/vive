-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Catalog
import Vive.Compiler.Correspondence.FrameReader
import Vive.Surface.Package.FramedText
import Vive.Surface.Frame.Pending
import Vive.Source.Comments

/-! Locate an authored frame or a generated helper in the retained
    declarations. Indented headers use the scope at their own row. -/
namespace Vive.Compiler.Correspondence
open Core

structure Layouts where
  schemas : List Source.Module
  literals : Std.HashMap String Source.Declaration
  bindings : Std.HashMap (String × String) Source.Signature
  fields : List ByteFields
  types : Option (Thunk (Result TypeScope))
  privateVariants : Std.HashMap String (List (List String))
  providers : Thunk (Result (Std.HashMap String Proc))

def bindLayouts (schemas : Thunk (Result Layouts)) (file : String)
    (s : Frame.Source) : Result Frame.Source := do
  let layouts ← schemas.get
  let calls := {s.environment.calls with aliasScope := layouts.types <|> s.environment.calls.aliasScope}
  let s := {s with literals := layouts.literals,byteFields := layouts.fields,environment := {s.environment with calls}}
  unless s.signature.entry.any (· matches .group _) ||
      (s.signature.ok.fields ++ s.signature.err.fields).any (·.startsWith "%") do return s
  let s := {s with layouts := layouts.schemas}
  let decl ← s.expand file #[]
  let some p := decl.procedure | throw "missing framed declaration"
  let facts := (layouts.bindings[(file,p.name)]?).map (·.formals) |>.getD []
  let entry := p.frame.entry.map fun
    | .slot f =>
      let inferred := (facts.find? (·.name == f.name)).bind (·.type)
      Source.Field.slot {f with type := f.type <|> inferred}
    | other => other
  return {s with signature := {p.frame with entry}}

/-- Restrict resident-worker replay to the parent encoded by its
    generated name. Package linkage may qualify the lexical spelling. -/
def exchangeOwner (target : Proc) (parent : Source.Procedure) : Bool :=
  let stem := Surface.Frame.workerPrefix .exchange (parent.name.takeWhile (· != '<'))
  target.name.startsWith stem || (target.sourceName.splitOn stem).length > 1

def mayLift (target : Proc) (source : Frame.Source) :=
  source.body.tokens.any (·.text == "fn") || source.declaration.procedure.any (exchangeOwner target)

/-- A helper reuses its parent's retained lexical body. Its declaration
    and frame belong to the helper returned by elaborating that body. -/
def lifted (file : String) (target : Proc) (s : Frame.Source) : Result (Option Authored) := do
  unless mayLift target s do return none
  (← s.elaborate file).helpers.findSomeM? (select target.name s)
where
  select (proc : String) (s : Frame.Source) (helper : Source.Declaration) : Result (Option Authored) := do
    let some callee := helper.procedure | return none
    let sig ← declaredProc callee.name
    if s.resolve sig.name != some proc then return none
    let child := {s with enclosing := some (s.declaration,s.signature)
                         declaration := helper, signature := callee.frame, params := sig.params}
    return some (.framed child)

/-- Prefer a directly named frame to its generated workers. Rebuild
    enclosing frames only when the direct scan has no match. -/
def chooseFrame (layouts : Thunk (Result Layouts)) (file : String) (target : Proc) (entries : Array α)
    (read : α → Result (Option (String × Frame.Source))) : Result (Option Authored) := do
  let mut scopes := []
  for item in entries do
    let some (name,source) ← read item | continue
    if source.resolve name == some target.name then return some (.framed (← bindLayouts layouts file source))
    if mayLift target source then scopes := source :: scopes
  scopes.findSomeM? fun s => do lifted file target (← bindLayouts layouts file s)

def frameSource (layouts : Thunk (Result Layouts)) (environment : Source.FrameInterface) (unit : Surface.Frame.Pending)
    (file : String) (target : Proc) (types : Surface.Frame.TypeNames) (resolve : String → Option String) :
    Result (Option Authored) :=
  chooseFrame layouts file target unit.unit.declarations fun d => do
    let some f := d.procedure | return none
    let sig ← declaredProc f.name
    let some body := unit.bodies[(d.header.number,d.header.column)]? | return none
    return some (sig.name,{signature := f.frame,body,types,resolve,params := sig.params,declaration := d,environment})

namespace LogicalSource

abbrev Header := Surface.Frame.Logical.Header

/-- Declarations and defaults visible just before a logical header. -/
structure Scope where
  arithmetic : Source.ArithmeticMode
  imports : List Vive.Std.Library
  shapes : Surface.Frame.RecordShapes
  defaults : Surface.Frame.PlaceTypes
  qualifier : String

def visible (hidden : Std.HashSet Nat) (row : Source.Rows.Row) :=
  !hidden.contains row.number && Source.Rows.topLevel row.slice

/-- Read the same directives as the forward loader. The header
    inventory exposes public shapes, and prior private records are
    also visible inside their defining file. -/
def Scope.observe (environment : Source.FrameInterface) (file : String) (hidden : Std.HashSet Nat)
    (s : Scope) (row : Source.Rows.Row) : Result Scope := do
  unless visible hidden row do return s
  let decl := if Source.Headers.productHead row.slice then
    let stop := Source.Rows.endIndented row.slice.str row.after
    let text := row.slice.str.extract row.slice.startPos ⟨stop.byte⟩
    Source.Headers.indentedProduct (some file) text row.number s.defaults.defaultType environment.codes
  else
    pure {header := ⟨row.number,Source.lineTokens row.slice,some file,1⟩}
  let d := environment.calls.nominals.declaration (← decl)
  let library := match d.words with
    | ["import",name] => (Vive.Std.Library.resolve name).toOption
    | _ => none
  let places := if Source.Bodies.isPlaceDeclaration row.slice then
    Surface.Frame.Logical.placeTypes file row.number row.slice.toString s.defaults else .ok s.defaults
  let namespace_ := if Source.Bodies.isNamespace row.slice then
    Source.Bodies.namespacePrefix file row.number row.slice else .ok s.qualifier
  return {
    arithmetic := (Surface.Frame.arithmeticMode? row.slice).getD s.arithmetic
    imports := library.toList ++ s.imports
    shapes := s.shapes.declare d
    defaults := ← places
    qualifier := ← namespace_}

def preceding (schemas : Thunk (Result Layouts)) (environment : Source.FrameInterface)
    (file : String) (hidden : Std.HashSet Nat) (prior : Array Source.Rows.Row) : Result Scope := do
  let variants := (← schemas.get).privateVariants.getD file []
  let shapes := variants.foldl Surface.Frame.RecordShapes.add environment.shapes
  prior.foldlM (Scope.observe environment file hidden) ⟨.checked,[],shapes,{},""⟩

/-- The retained inventory is keyed by one-based physical line numbers. -/
def row? (rows : Array Source.Rows.Row) : Nat → Option Source.Rows.Row
  | 0 => none
  | n+1 => rows[n]?

def candidate (schemas : Thunk (Result Layouts)) (environment : Source.FrameInterface)
    (file : String) (target : Proc) (captured : Surface.Package.FramedText) (resolve : String → Option String)
    (rows : Array Source.Rows.Row) (hidden : Std.HashSet Nat) (own : Bool) (item : Nat × Header) : Result (Option Authored) := do
  let (line,h) := item
  let some d := h.declaration.procedure | return none
  let sig ← declaredProc d.name
  if h.declaration.isTypedAssembly || h.declaration.words.head? == some "foreign" then return none
  let some row := row? rows line | return none
  let body := (Source.Rows.indented row).1
  if !own && (body.splitOn "fn").length ≤ 1 && !exchangeOwner target d then return none
  let types := captured.names.types
  let localScope := {environment with codes := Surface.Frame.Logical.CodeScope.withTypes environment.codes types,
                                      calls.nominals := environment.calls.nominals.insertMany types}
  let scope ← preceding schemas localScope file hidden (rows.extract 0 (line-1))
  let codes := Surface.Frame.Logical.CodeScope.forHeader environment.codes types h
  let environment := {environment with codes}
  let body ← h.body file body (row.number+1) (h.collections environment.codes scope.shapes types) captured.sites
  let logical ← h.exits scope.arithmetic scope.qualifier
  let source : Frame.Source := {
    signature := d.frame,body := ⟨body,logical⟩,types := captured.names.types,resolve,params := sig.params
    expansion := captured.expansion
    declaration := h.declaration,environment := {environment with shapes := scope.shapes}
    defaults := scope.defaults,imports := scope.imports}
  let source ← bindLayouts schemas file source
  if own then return some (.framed source)
  lifted file target source

def targets (resolve : String → Option String) (proc : String) (item : Nat × Header) :=
  item.2.declaration.procedure.any fun d => resolve (Source.Targets.name d.name) == some proc

/-- Prefer the named header. Otherwise search the enclosing bodies
    for the helper whose resolved name matches the requested worker. -/
def find (schemas : Thunk (Result Layouts)) (environment : Source.FrameInterface)
    (file : String) (target : Proc) (captured : Surface.Package.FramedText)
    (resolve : String → Option String) : Result (Option Authored) :=
  let environment := {environment with tables := captured.tables}
  let headers := captured.headers.toList
  let hidden := Source.Comments.hidden captured.text
  let read := candidate schemas environment file target captured resolve (Source.Rows.all captured.text) hidden
  match headers.find? (targets resolve target.name) with
  | some item => read true item
  | none => headers.findSomeM? (read false)

end LogicalSource

end Vive.Compiler.Correspondence
