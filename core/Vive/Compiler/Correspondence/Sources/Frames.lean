-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex.FirstResult
import Vive.Compiler.Correspondence.Catalog
import Vive.Compiler.Correspondence.FrameReader
import Vive.Surface.Package.FramedText
import Vive.Source.Comments
import Vive.Surface.Frame.Family.Arithmetic

/-! Locate an authored frame or a generated helper in the retained
    declarations. Indented headers use the scope at their own row. -/
namespace Vive.Compiler.Correspondence
open Core

structure Layouts where
  schemas : Frame.Schemas
  literals : Std.HashMap String Source.Declaration
  bindings : Std.HashMap (String × String) Source.Signature
  inherited : Std.HashSet String := {}
  fields : List ByteFields
  types : Option (Thunk (Result TypeScope))
  providers : Thunk (Result (Std.HashMap String Proc))

def bindLayouts (schemas : Thunk (Result Layouts)) (file worker : String)
    (s : Frame.Source) : Result Frame.Source := do
  let layouts ← schemas.get
  let fields := if layouts.fields.isEmpty then [] else ByteFields.visible layouts.fields s.types.bindings.toList
  let s := {s with layouts := layouts.schemas,literals := layouts.literals,byteFields := fields,
                   inheritedProgress := layouts.inherited.contains worker,
                   declaredTypes := layouts.types <|> s.declaredTypes}
  unless Frontend.Layouts.grouped s.signature do return s
  let decl ← s.expand file #[]
  let some p := decl.procedure | throw "missing framed declaration"
  let stem := Vive.Source.Targets.name p.name
  let linked := Vive.Source.Targets.withName p.name stem ((s.resolve stem).getD stem)
  let facts := (layouts.bindings[(file,linked)]?).map (·.formals) |>.getD []
  let entry := p.frame.entry.map fun
    | .slot f =>
      let inferred := (facts.find? (·.name == f.name)).bind (·.type)
      Source.Field.slot {f with type := f.type <|> inferred}
    | other => other
  return {s with signature := {p.frame with entry}}

/-- Package linkage may qualify the stem. Without a lexical function
    only exchange and task stems admit worker replay. -/
def generatedOwner (target : Proc) (parent : Source.Procedure)
    (kinds : List Surface.Frame.WorkerKind := [.exchange,.task]) : Bool :=
  let name := parent.name.takeWhile (· != '<')
  kinds.any fun kind =>
    let stem := Surface.Frame.workerPrefix kind name
    target.name.startsWith stem || (target.sourceName.splitOn stem).length > 1

def mayLift (target : Proc) (source : Frame.Source) :=
  source.body.tokens.any (·.text == "fn") || source.declaration.procedure.any (generatedOwner target ·)

/-- A helper reuses its parent's retained lexical body. Its declaration
    and frame belong to the helper returned by elaborating that body. -/
def lifted (file : String) (target : Proc) (s : Frame.Source) : Result (Option Frame.Source) := do
  unless mayLift target s do return none
  (← s.elaborate file).helpers.findSomeM? (select target.name s)
where
  select (proc : String) (s : Frame.Source) (helper : Source.Declaration) : Result (Option Frame.Source) := do
    let some callee := helper.procedure | return none
    let sig ← declaredProc callee.name
    if s.resolve sig.name != some proc then return none
    let child := {s with enclosing := some (s.declaration,s.signature)
                         declaration := helper, signature := callee.frame, params := sig.params}
    return some child

namespace LogicalSource

abbrev Header := Surface.Frame.Logical.Header

/-- Lexical directives in effect just before a logical header. -/
structure Scope where
  arithmetic : Source.ArithmeticMode
  imports : List Vive.Std.Library
  qualifier : String
  parents : List (String × Source.ArithmeticMode)
  section_ : Source.Rows.Section

/-- Recover ambient arithmetic, namespaces and protocols from the authored rows. -/
def Scope.directive (file : String)
    (sites : Array Surface.Frame.RowOrigin) (s : Scope) (row : Source.Rows.Row) : Result Scope := do
  unless Source.Rows.topLevel row.slice do return s
  let imports ← if Source.fileGroupDirective row.slice then do
      let (items,_) ← Source.FileImport.readRow file row
      pure <| items.foldl (fun libs item => item.protocol?.elim libs (· :: libs)) s.imports
    else pure s.imports
  let scope ← if Source.Bodies.isNamespace row.slice then do
      let qualifier := s.qualifier ++ (← Source.Bodies.namespacePrefix file row.number row.slice)
      let group := Surface.Frame.GroupBoundary.at sites row.number
      pure {s with qualifier,arithmetic := group.mode s.arithmetic,parents := (s.qualifier,s.arithmetic) :: s.parents}
    else if Source.Bodies.isNamespaceEnd row.slice then do
      let (qualifier,arithmetic) :: parents := s.parents | throw "unexpected namespace dedent"
      pure {s with qualifier,arithmetic,parents}
    else pure {s with arithmetic := (Surface.Frame.arithmeticMode? row.slice).getD s.arithmetic}
  return {scope with imports}

def Scope.observe (file : String) (sites : Array Surface.Frame.RowOrigin)
    (s : Scope) (row : Source.Rows.Row) : Result Scope := do
  let (section_,visible) := s.section_.advance row.slice
  let after_ ← if visible then s.directive file sites row else pure s
  return {after_ with section_}

def preceding (file : String) (sites : Array Surface.Frame.RowOrigin) (prior : Array Source.Rows.Row) : Result Scope :=
  prior.foldlM (Scope.observe file sites) ⟨.checked,[],"",[],.declarations⟩

/-- Pair each row with the scope immediately before it. A bad directive
    affects only later rows. -/
def scan (file : String)
    (sites : Array Surface.Frame.RowOrigin) (rows : Array Source.Rows.Row) :=
  rows.foldl (init := (#[],preceding file sites #[])) fun (index,prior) row =>
    (index.push (row,prior),prior >>= fun s => s.observe file sites row)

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
  let rows := Thunk.mk fun _ =>
    (scan file snapshot.sites (Source.Rows.all snapshot.text)).1
  ⟨schemas,file,snapshot,env.forBody snapshot.sites,snapshot.headers.toList,rows⟩

/-- The retained inventory is keyed by one-based physical line numbers. -/
def row? (rows : Array α) : Nat → Option α
  | 0 => none
  | n+1 => rows[n]?

def candidate (doc : Document) (target : Proc) (resolve : String → Option String)
    (own : Bool) (item : Nat × Header) : Result (Option Frame.Source) := do
  let (line,h) := item
  let some d := h.declaration.procedure | return none
  let sig ← declaredProc d.name
  if h.instructions || h.declaration.words.head? == some "extern" then return none
  let some (row,prior) := row? doc.rows.get line | return none
  let last := row.through h.trailing
  let body := (Source.Rows.indented last).1
  if !own && (body.splitOn "fn").length ≤ 1 && !generatedOwner target d then return none
  let scope ← prior
  let types := sig.params.foldl Surface.Frame.TypeNames.erase doc.snapshot.names.types
  let body ← h.body doc.file body (last.number+1) (h.collections doc.env) doc.snapshot.sites
  let logical := h.exits scope.arithmetic scope.qualifier
  let source : Frame.Source := {
    signature := d.frame,body := ⟨body,logical⟩,types,resolve,params := sig.params
    expansion := doc.snapshot.expansion
    declaration := h.declaration,environment := doc.env
    defaults := h.headers.defaults.forBody,imports := scope.imports}
  let source ← bindLayouts doc.schemas doc.file target.name source
  if own then return some source
  lifted doc.file target source

def targets (resolve : String → Option String) (proc : String) (item : Nat × Header) :=
  item.2.declaration.procedure.any fun d => resolve (Source.Targets.name d.name) == some proc

/-- Use the reported row as a search hint. Expanded declarations can
    share one site, so try the closure's lexical stem there. -/
def enclosingRow (doc : Document) (target : Proc) :=
  if doc.snapshot.sites.isEmpty then
    let line := (target.location.toSubstring.takeRightWhile (· != ':')).toNat?.getD 0
    doc.headers.foldl (fun row (i,_) => if i ≤ line then max i row else row) 0
  else
    let hit := doc.headers.find? fun (_,h) => h.declaration.procedure.any (generatedOwner target · [.closure])
    (hit.map Prod.fst).getD 0

/-- Prefer the named header. Otherwise search the enclosing bodies
    for the helper whose resolved name matches the requested worker. -/
def find (doc : Document) (target : Proc) (resolve : String → Option String) : Result (Option Frame.Source) :=
  let read := candidate doc target resolve
  match doc.headers.find? (targets resolve target.name) with
  | some item => read true item
  | none =>
    let row := enclosingRow doc target
    match doc.snapshot.headers[row]?.map fun h => read false (row,h) with
    | some (.ok (some worker)) => .ok (some worker)
    | _ => doc.headers.findSomeM? (read false)

end LogicalSource

end Vive.Compiler.Correspondence
