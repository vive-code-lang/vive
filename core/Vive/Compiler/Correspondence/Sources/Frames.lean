-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex.FirstResult
import Vive.Compiler.Correspondence.Catalog
import Vive.Compiler.Correspondence.FrameReader
import Vive.Surface.Package.FramedText
import Vive.Surface.Frame.Pending
import Vive.Source.Comments
import Vive.Source.Headers
import Vive.Surface.Frame.Family.Arithmetic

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
  families : List Proc := []

def bindLayouts (schemas : Thunk (Result Layouts)) (file : String)
    (s : Frame.Source) : Result Frame.Source := do
  let layouts ← schemas.get
  let calls := {s.environment.calls with aliasScope := layouts.types <|> s.environment.calls.aliasScope}
  let s := {s with layouts := layouts.schemas,literals := layouts.literals,byteFields := layouts.fields,
                   families := layouts.families,environment := {s.environment with calls}}
  unless s.signature.entry.any (· matches .group _) ||
      (s.signature.ok.fields ++ s.signature.err.fields).any (·.startsWith "%") do return s
  let decl ← s.expand file #[]
  let some p := decl.procedure | throw "missing framed declaration"
  let facts := (layouts.bindings[(file,p.name)]?).map (·.formals) |>.getD []
  let entry := p.frame.entry.map fun
    | .slot f =>
      let inferred := (facts.find? (·.name == f.name)).bind (·.type)
      Source.Field.slot {f with type := f.type <|> inferred}
    | other => other
  return {s with signature := {p.frame with entry}}

/-- Restrict resident and task worker replay to their lexical parent.
    Package linkage may qualify a generated name. -/
def generatedOwner (target : Proc) (parent : Source.Procedure) : Bool :=
  let name := parent.name.takeWhile (· != '<')
  [Surface.Frame.WorkerKind.exchange,.task].any fun kind =>
    let stem := Surface.Frame.workerPrefix kind name
    target.name.startsWith stem || (target.sourceName.splitOn stem).length > 1

def mayLift (target : Proc) (source : Frame.Source) :=
  source.body.tokens.any (·.text == "fn") || source.declaration.procedure.any (generatedOwner target)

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

def familyTypes (sig : ProcedureName) (target : Proc) : List Ty :=
  if sig.floatFamily then (floatInstance? target.name).elim [] fun (_,precision) => [.fp precision]
  else []

/-- Keep the declarations with bodies in source order, including any
    name error at its original position. A later error cannot mask an
    earlier match. The resolver still belongs to the requesting worker. -/
abbrev FrameEntries := Array (Result (ProcedureName × Frame.Source))

def FrameEntries.of (unit : Surface.Frame.Pending) : FrameEntries :=
  unit.unit.declarations.filterMap fun d => do
    let f ← d.procedure
    match declaredProc f.name with
    | .error e => return .error e
    | .ok sig =>
      let body ← unit.body? d
      return .ok (sig,{signature := f.frame,body,params := sig.params,declaration := d})

/-- A reader keeps the same file and lexical scope across worker queries. -/
structure WorkerReader where
  read : Proc → Result (Option Authored)

def instantiateFrame (scope : Frame.Source → Frame.Source) (resolve : String → Option String)
    (target : Proc) (entry : ProcedureName × Frame.Source) : Frame.Source :=
  {scope entry.2 with resolve,inst := familyTypes entry.1 target}

/-- Prefer a directly named declaration. Only generated workers need
    the reverse search through possible enclosing frames. -/
def chooseFrame (layouts : Thunk (Result Layouts)) (file : String) (entries : FrameEntries)
    (resolve : String → Option String) (scope : Frame.Source → Frame.Source := id) : WorkerReader :=
  let named := Analysis.NameIndex.firstResult (fun entry => resolve entry.1.name) entries.toList
  ⟨fun target => do
    let source := instantiateFrame scope resolve target
    if let some entry ← named.get target.name then
      return some (.framed (← bindLayouts layouts file (source entry)))
    entries.findSomeRevM? fun entry => do
      let s := source (← entry)
      unless mayLift target s do return none
      lifted file target (← bindLayouts layouts file s)⟩

def frameSource (layouts : Thunk (Result Layouts)) (environment : Source.FrameInterface) (frames : FrameEntries)
    (file : String) (types : Surface.Frame.TypeNames) (resolve : String → Option String) : WorkerReader :=
  chooseFrame layouts file frames resolve fun source => {source with environment,types}

namespace LogicalSource

abbrev Header := Surface.Frame.Logical.Header

/-- Declarations and defaults visible just before a logical header. -/
structure Scope where
  arithmetic : Source.ArithmeticMode
  imports : List Vive.Std.Library
  shapes : Surface.Frame.RecordShapes
  defaults : Surface.Frame.PlaceTypes
  qualifier : String
  parents : List (String × Surface.Frame.PlaceTypes)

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
  let scope ← if Source.Bodies.isNamespace row.slice then do
      let qualifier := s.qualifier ++ (← Source.Bodies.namespacePrefix file row.number row.slice)
      pure {s with qualifier, parents := (s.qualifier,s.defaults) :: s.parents}
    else if Source.Bodies.isNamespaceEnd row.slice then do
      let (qualifier,defaults) :: parents := s.parents | throw "unexpected namespace dedent"
      pure {s with qualifier,defaults,parents}
    else pure {s with defaults := ← places}
  return {
    scope with
    arithmetic := (Surface.Frame.arithmeticMode? row.slice).getD s.arithmetic
    imports := library.toList ++ s.imports
    shapes := s.shapes.declare d}

def preceding (schemas : Thunk (Result Layouts)) (environment : Source.FrameInterface)
    (file : String) (hidden : Std.HashSet Nat) (prior : Array Source.Rows.Row) : Result Scope := do
  let variants := (← schemas.get).privateVariants.getD file []
  let shapes := variants.foldl Surface.Frame.RecordShapes.add environment.shapes
  prior.foldlM (Scope.observe environment file hidden) ⟨.checked,[],shapes,{},"",[]⟩

/-- Pair each row with the scope immediately before it. A bad directive
    affects only later rows. -/
def scan (schemas : Thunk (Result Layouts)) (env : Source.FrameInterface) (file : String)
    (hidden : Std.HashSet Nat) (rows : Array Source.Rows.Row) :=
  rows.foldl (init := (#[],preceding schemas env file hidden #[])) fun (index,prior) row =>
    (index.push (row,prior),prior >>= fun s => s.observe env file hidden row)

/-- One physical file may supply many workers with different resolvers.
    Scan its lexical directives once, when a worker first needs a row. -/
structure Document where
  schemas : Thunk (Result Layouts)
  file : String
  snapshot : Surface.Package.FramedText
  env : Source.FrameInterface
  headers : List (Nat × Header)
  rows : Thunk (Array (Source.Rows.Row × Result Scope))

def prepare (schemas : Thunk (Result Layouts)) (env : Source.FrameInterface)
    (file : String) (snapshot : Surface.Package.FramedText) : Document :=
  let env := {env with tables := snapshot.tables}
  let rows := Thunk.mk fun _ =>
    let types := snapshot.names.types
    let localScope := {env with codes := Surface.Frame.Logical.CodeScope.withTypes env.codes types,
                                calls.nominals := env.calls.nominals.insertMany types}
    (scan schemas localScope file (Source.Comments.hidden snapshot.text) (Source.Rows.all snapshot.text)).1
  ⟨schemas,file,snapshot,env,snapshot.headers.toList,rows⟩

/-- The retained inventory is keyed by one-based physical line numbers. -/
def row? (rows : Array α) : Nat → Option α
  | 0 => none
  | n+1 => rows[n]?

def candidate (doc : Document) (target : Proc) (resolve : String → Option String)
    (own : Bool) (item : Nat × Header) : Result (Option Authored) := do
  let (line,h) := item
  let some d := h.declaration.procedure | return none
  let sig ← declaredProc d.name
  if h.declaration.isTypedAssembly || h.declaration.words.head? == some "extern" then return none
  let some (row,prior) := row? doc.rows.get line | return none
  let body := (Source.Rows.indented row).1
  if !own && (body.splitOn "fn").length ≤ 1 && !generatedOwner target d then return none
  let scope ← prior
  let types := doc.snapshot.names.types
  let codes := Surface.Frame.Logical.CodeScope.forHeader doc.env.codes types h
  let environment := {doc.env with codes,shapes := scope.shapes}
  let body ← h.body doc.file body (row.number+1) (h.collections codes scope.shapes types) doc.snapshot.sites
  let logical ← h.exits scope.arithmetic scope.qualifier
  let source : Frame.Source := {
    signature := d.frame,body := ⟨body,logical⟩,types,resolve,params := sig.params
    inst := familyTypes sig target
    expansion := doc.snapshot.expansion
    declaration := h.declaration,environment
    defaults := scope.defaults,imports := scope.imports}
  let source ← bindLayouts doc.schemas doc.file source
  if own then return some (.framed source)
  lifted doc.file target source

def targets (resolve : String → Option String) (proc : String) (item : Nat × Header) :=
  item.2.declaration.procedure.any fun d => resolve (Source.Targets.name d.name) == some proc

/-- Prefer the named header. Otherwise search the enclosing bodies
    for the helper whose resolved name matches the requested worker. -/
def find (doc : Document) (target : Proc) (resolve : String → Option String) : Result (Option Authored) :=
  let read := candidate doc target resolve
  match doc.headers.find? (targets resolve target.name) with
  | some item => read true item
  | none => doc.headers.findSomeM? (read false)

end LogicalSource

end Vive.Compiler.Correspondence
