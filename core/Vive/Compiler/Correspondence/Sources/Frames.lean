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

/-- Fill unannotated places from the other declarations in lexical scope. -/
def Layouts.signature (layouts : Layouts) (file : String) (s : Frame.Source) : Result Source.Signature := do
  let decl ← s.expand file #[]
  let some p := decl.procedure | throw "missing framed declaration"
  let stem := Vive.Source.Targets.name p.name
  let linked := Vive.Source.Targets.withName p.name stem ((s.resolve stem).getD stem)
  let facts := (layouts.bindings[(file,linked)]?).map (·.formals) |>.getD []
  let entry := p.frame.entry.map fun
    | .slot f => Source.Field.slot {f with type := f.type <|> (facts.find? (·.name == f.name)).bind (·.type)}
    | other => other
  return {p.frame with entry}

def bindLayouts (schemas : Thunk (Result Layouts)) (file worker : String)
    (s : Frame.Source) : Result Frame.Source := do
  let layouts ← schemas.get
  let fields := if layouts.fields.isEmpty then [] else ByteFields.visible layouts.fields s.types.bindings.toList
  let s := {s with layouts := layouts.schemas,literals := layouts.literals,byteFields := fields,
                   inheritedProgress := layouts.inherited.contains worker,
                   declaredTypes := layouts.types <|> s.declaredTypes}
  unless Frontend.Layouts.grouped s.signature do return s
  return {s with signature := ← layouts.signature file s}

/-- A lexical owner always precedes slice projection and helper selection. -/
def Frame.Source.owner (s : Frame.Source) : Frame.Source := {s with enclosing := none,slice? := none}

structure Owner (file : String) where
  base : Frame.Source
  readers : FrameReaders (Framed.enclosing base.owner) file := {}

def Owner.direct (o : Owner file) : Recorded :=
  let source := o.base.owner
  ⟨source,file,o.readers.select (source.specialize [])⟩

def Owner.link (o : Owner file) (resolve : String → Option String) (inheritedProgress : Bool) : Owner file :=
  let base := {o.base with resolve,inheritedProgress}
  ⟨base,o.readers⟩

/-- A helper reuses its parent's retained lexical body. Its declaration
    and frame belong to the helper returned by elaborating that body. -/
def lifted (file : String) (target : Proc) (o : Owner file) : Result (Option Recorded) := do
  let s := o.base.owner
  let some (helper,callee,sig) ← (← o.readers.surface.val.get).helpers.findSomeM? (select target.name s)
    | return none
  let child : Frame.Source := {s with enclosing := some (s.declaration,s.signature)
                                      declaration := helper, signature := callee.frame, params := sig.params}
  return some ⟨child,file,o.readers.select (child.specialize [])⟩
where
  select (proc : String) (s : Frame.Source) (helper : Source.Declaration) :
      Result (Option (Source.Declaration × Source.Procedure × ProcedureName)) := do
    let some callee := helper.procedure | return none
    let sig ← declaredProc callee.name
    if s.resolve sig.name != some proc then return none
    return some (helper,callee,sig)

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
structure Context where
  schemas : Thunk (Result Layouts)
  file : String
  snapshot : Surface.Package.FramedText
  env : Source.FrameInterface
  rows : Thunk (Array (Source.Rows.Row × Result Scope))

/-- The retained inventory is keyed by one-based physical line numbers. -/
def row? (rows : Array α) : Nat → Option α
  | 0 => none
  | n+1 => rows[n]?

/-- Layout inference for a grouped header can depend on the linked
    name. Other headers share their two lexical readings across helpers. -/
inductive Definition (file : String) where
  | flat (source : Owner file) (inherited : Std.HashSet String)
  | grouped (source : Frame.Source)

def definition (doc : Context) (source : Frame.Source) : Result (Definition doc.file) := do
  if Frontend.Layouts.grouped source.signature then return .grouped source
  let base ← bindLayouts doc.schemas doc.file "" source
  return .flat {base} (← doc.schemas.get).inherited

def Definition.link (doc : Context) (target : String) (resolve : String → Option String) :
    Definition doc.file → Result (Owner doc.file)
  | .flat source inherited => .ok (source.link resolve (inherited.contains target))
  | .grouped source => do
    let base ← bindLayouts doc.schemas doc.file target {source with resolve}
    return {base}

/-- Read a selected header in its lexical scope. -/
def headerBody (doc : Context) (item : Nat × Header) : Result (Option (Definition doc.file)) := do
  let (line,h) := item
  let some d := h.declaration.procedure | return none
  let sig ← declaredProc d.name
  if h.instructions || h.declaration.words.head? == some "extern" then return none
  let some (row,prior) := row? doc.rows.get line | return none
  let last := row.through h.trailing
  let text := (Source.Rows.indented last).1
  let scope ← prior
  let types := sig.params.foldl Surface.Frame.TypeNames.erase doc.snapshot.names.types
  let body ← h.body doc.file text (last.number+1) (h.collections doc.env) doc.snapshot.sites
  let logical := h.exits scope.arithmetic scope.qualifier
  return some (← definition doc {
    signature := d.frame,body := ⟨body,logical⟩,types,params := sig.params
    expansion := doc.snapshot.expansion
    declaration := h.declaration,environment := doc.env
    defaults := h.headers.defaults.forBody,imports := scope.imports})

structure Entry (file : String) where
  item : Nat × Header
  body : Thunk (Result (Option (Definition file)))

structure Document extends Context where
  headers : List (Entry file)

def entry (doc : Context) (item : Nat × Header) : Entry doc.file :=
  ⟨item,deferredIndex fun _ => headerBody doc item⟩

def prepare (schemas : Thunk (Result Layouts)) (env : Source.FrameInterface)
    (file : String) (snapshot : Surface.Package.FramedText) : Document :=
  let rows := Thunk.mk fun _ =>
    (scan file snapshot.sites (Source.Rows.all snapshot.text)).1
  let doc := Context.mk schemas file snapshot (env.forBody snapshot.sites) rows
  ⟨doc,snapshot.headers.toList.map (entry doc)⟩

def candidate (doc : Document) (target : Proc) (resolve : String → Option String)
    (own : Bool) (item : Entry doc.file) : Result (Option Recorded) := do
  let some body ← item.body.get | return none
  let source ← body.link doc.toContext target.name resolve
  if own then return some source.direct
  lifted doc.file target source

def targets (resolve : String → Option String) (proc : String) (item : Nat × Header) :=
  item.2.declaration.procedure.any fun d => resolve (Source.Targets.name d.name) == some proc

/-- Nested helpers keep their parent's stem inside the source name.
    Collect the suffix at each worker tag before scanning the headers. -/
private def workerStems (target : Proc) : List (Surface.Frame.WorkerKind × List String) :=
  let source := target.sourceName
  let parts := (source.toSubstring.splitOn "_").drop 1
  [Surface.Frame.WorkerKind.closure,.exchange,.task].filterMap fun k =>
    let hits := parts.filterMap fun part =>
      if part == k.label.toSubstring then some ("_" ++ source.extract part.startPos source.endPos) else none
    let hits := if target.name != source && ("_" ++ k.label ++ "_").isPrefixOf target.name
      then target.name :: hits else hits
    if hits.isEmpty then none else some (k,hits)

private def ownsWorker (stems : List (Surface.Frame.WorkerKind × List String))
    (parent : Source.Procedure) :=
  let n := Source.Targets.name parent.name
  stems.any fun (kind,names) =>
    let stem := Surface.Frame.workerPrefix kind n
    names.any stem.isPrefixOf

/-- In an ordinary file, try the nearest preceding header first.
    Expansion can map several different helpers to one original row. -/
private def parents (doc : Document) (target : Proc) : List {e // e ∈ doc.headers} :=
  let headers := doc.headers.attach
  if !doc.snapshot.sites.isEmpty then headers else
    let line := (target.location.toSubstring.takeRightWhile (· != ':')).toNat?.getD 0
    let row := doc.headers.foldl (fun row e => if e.item.1 ≤ line then max e.item.1 row else row) 0
    (headers.find? (·.val.item.1 == row)).toList ++ headers

/-- Prefer a named header. A stem only selects a candidate parent.
    Its elaborated helpers must still contain the exact linked worker. -/
def find (doc : Document) (target : Proc) (resolve : String → Option String) : Result (Option Recorded) :=
  let read := candidate doc target resolve
  match doc.headers.find? (fun e => targets resolve target.name e.item) with
  | some item => read true item
  | none =>
    let stems := workerStems target
    if stems.isEmpty then .ok none else
      (parents doc target).findSomeM? fun ⟨e,_⟩ =>
        if e.item.2.declaration.procedure.any (ownsWorker stems) then read false e else .ok none

end LogicalSource

end Vive.Compiler.Correspondence
