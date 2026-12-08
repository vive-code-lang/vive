-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Values
import Vive.Compiler.Correspondence.Control
import Vive.Compiler.Correspondence.Tables.Source
import Vive.Compiler.Correspondence.Definitions
import Vive.Compiler.Correspondence.Framed.Phrases
import Vive.Compiler.Package.Load
import Vive.Source.Comments

namespace Vive.Compiler.Correspondence
open Core

inductive Authored where
  | value (c : Expression.Source)
  | framed (s : Frame.Source)

abbrev Sources := String → Result Authored

/-- `none` denotes a supplied Core definition or archive boundary.
    An error interpreting a retained definition never becomes a Core body. -/
structure Catalog where
  bodies : Std.HashMap String (Thunk (Result (Option Authored)))
  tables : Tables.Pool := {}

/-- Reinterpret each reached declaration once across roots and specializations.
    An unreached or unrelated body requires no elaboration. -/
def Catalog.ofProgram (p : Checked) (read : CheckedProc → Result (Option Authored)) (tables : Tables.Pool := {}) : Catalog :=
  ⟨p.procs.foldl (fun m q => m.insert q.decl.name (Thunk.mk fun _ => read q)) {},tables⟩

def Catalog.lookup (catalog : Catalog) (name : String) : Result (Option Authored) :=
  match catalog.bodies[name]? with
  | some body => body.get
  | none => .error s!"missing source classification for '{name}'"

instance : CoeFun Catalog (fun _ => String → Result (Option Authored)) := ⟨Catalog.lookup⟩

private def missing : Result α := .error "no retained, unambiguous Surface definition for this procedure"

def Catalog.retained (catalog : Catalog) : Sources := fun name => do
  (← catalog name).elim missing pure

structure Layouts where
  schemas : List Source.Module
  literals : Std.HashMap String Source.Declaration
  bindings : Std.HashMap (String × String) Source.Signature
  fields : List ByteFields
  types : Option (Thunk (Result TypeScope))
  privateVariants : Std.HashMap String (List (List String))
  providers : Thunk (Result (Std.HashMap String Proc))

/-- Group members with no advertised type collect evidence across the
    source call graph. Keep the schemas to expand explicit argument cuts. -/
private def frameLayouts (p : Checked) (tables : Tables.Pool) (modules : List Source.Module) : Result Layouts := do
  let schemas := modules.filterMap fun m =>
    let declarations := m.declarations.filter (·.words.head? == some "frame")
    if declarations.isEmpty then none else some {m with declarations}
  let mut bindings := {}
  let mut fields := []
  let mut hosts := []
  let mut aliases := []
  let mut variants := {}
  for m in ← Frontend.Layouts.resolve modules do
    let file := m.file.getD ""
    let owned := m.declarations.toList.filterMap fun d =>
      if d.isPrivate && d.words.head? == some "variant" then some d.words else none
    variants := variants.insert file owned
    for d in m.declarations do
      match d.words with
      | "bytefields" :: _ => fields := (← ByteFields.parse d.words) :: fields
      | "host" :: n :: _ => hosts := n :: hosts
      | "type" :: _ => aliases := (← parseAlias d.header.location d.words) :: aliases
      | _ => pure ()
      if let some f := d.procedure then bindings := bindings.insert (file,f.name) f.frame
  let types := if hosts.isEmpty then none else some (Thunk.mk fun _ =>
    TypeScope.prepare aliases (p.records.map fun r => (r.name,r.params.length)) hosts)
  return ⟨schemas,tables.declarations,bindings,fields,types,variants,Thunk.mk fun _ => tables.names.providers modules⟩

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

private abbrev ValueTable := Std.HashMap String Expression.Source
private abbrev ValueSources := String → Option Expression.Source

/-- Derive generated span and task adapters from their owning source, only
    when a queried worker is absent from the authored declaration table. -/
private def adapters (values : ValueTable) : ValueTable := Id.run do
  let mut result := {}
  for (_,c) in values do
    let .ok (_,body) := Values.lower c | continue
    for (d,index) in body.helpers.zipIdx do
      let some key := d.procedure.bind (fun p => c.resolve p.name) | continue
      result := result.insert key {c with adapter? := some index}
  return result

/-- Reuse the source layout planner's exact worker symbols. Several closed
    instances may have the same authored name and source location. -/
def valueDeclarations (front : Surface.Pipeline) (layouts : Std.HashMap String Surface.ProcedureLayout)
    (resolve : String → Option String) : Std.HashMap String Expression.Source := Id.run do
  let m := front.checked
  let mut names := {}
  for (n,plan) in layouts do
    if let some key := resolve plan.name then names := names.insert n key
  let templates := m.instances
  let mut result : ValueTable := {}
  for f in m.functions do
    unless f.decl.value matches .function {body := .statements _,..} do continue
    let n := f.decl.name.text
    if let some key := names[n]? then
      result := result.insert key {
        types := m.types,fn := f,names,templates,layouts,resolve
        providers := front.providers,operands := front.operandTemps n}
  return result

private def valueSources (front : Surface.Pipeline) (layouts : Std.HashMap String Surface.ProcedureLayout)
    (resolve : String → Option String) : ValueSources :=
  let result := valueDeclarations front layouts resolve
  let extra := Thunk.mk fun _ => adapters result
  fun n => result[n]?.orElse fun _ => extra.get[n]?

/-- A physical declaration can enclose either Surface language. Ask
    the source loader for the block before it emits any instructions. -/
def directSource (schemas : Thunk (Result Layouts)) (environment : Source.FrameInterface)
    (file : String) (target : Proc) (captured : Surface.Package.FramedText)
    (resolve : String → Option String) : Result (Option Authored) := do
  if let some body ← LogicalSource.find schemas environment file target captured resolve then return some body
  unless Source.hasEmbedded captured.text do return none
  let env := {environment with tables := captured.tables}
  let (unit,blocks) ← Source.embeddedBodies captured.text file env
  let imports := unit.imports.filterMap fun i => (Vive.Std.Library.resolve i).toOption
  let selected ← chooseFrame schemas file target blocks.frames fun (d,tokens,shapes) => do
    let p := d.procedure.get!
    let sig ← declaredProc p.name
    let tokens := Surface.Frame.Logical.privateTokens captured.sites tokens
    let source : Frame.Source := {
      signature := p.frame,body := {tokens},params := sig.params
      expansion := captured.expansion
      declaration := d,types := captured.names.types,environment := {env with shapes},imports,resolve}
    return some (sig.name,source)
  if let some body := selected then return some body
  if blocks.values.isEmpty then return none
  let bodies ← Surface.mapFramedValues file unit.declarations blocks.values env.calls
    fun _ types fn _ layouts => pure (types,fn,layouts)
  let some (types,_,layouts) := bodies[0]? | return none
  let checked : Surface.CheckedModule := {types,functions := bodies.map (·.2.1)}
  return (valueSources ⟨#[],checked,{},#[]⟩ layouts resolve target.name).map fun s =>
    Authored.value {s with expansion := captured.expansion}

private def moduleSources (files : Source.Files) (names : Definitions) (file : String) : Result ValueSources := do
  let some snapshot := files.surfaceCaptures[file]? | missing
  let docs := files.lexicalTexts.insertMany files.texts
  let f ← Surface.Frontend.admit (← Surface.ModuleGraph.restore snapshot docs)
  let scope := files.names.getD file {}
  let (layouts,_) ← f.physical
  return valueSources f.toPipeline layouts (names.resolve file ∘ scope.symbol)

private def mixedSources (files : Source.Files) (names : Definitions) (file : String) : Result ValueSources := do
  let (_,_,front) ← match files.surfaceCaptures[file]? with
    | some c => Source.frameGraph (← Surface.ModuleGraph.restore c (files.lexicalTexts.insertMany files.texts))
    | none =>
      let some text := files.texts.lookup file | missing
      Source.frameWithValues file text (some file)
  let some front := front | missing
  let scope := files.names.getD file {}
  let (_,targets) := Source.valueCalls front.graph
  let (layouts,_) ← front.physical targets
  return valueSources front.toPipeline layouts (names.resolve file ∘ scope.symbol)

/-- An external worker has a declared ABI but no Surface body. Resolve
    its name against the captured declaration, including vtable members. -/
private def declaredProvider (layouts : Thunk (Result Layouts)) (names : Definitions) (p : Checked)
    (q : CheckedProc) : Result Bool := do
  let some d := (← (← layouts.get).providers.get)[q.decl.name]? | do
    if q.decl.nativeLeaf matches some (.external _) | some (.indirect _) then
      throw s!"missing declaration for foreign worker '{q.decl.sourceName}'"
    return false
  let d := {d with callback := ← names.callback p d}
  if Selection.SameContract d q.decl then return true
  throw s!"provider declaration differs at '{q.decl.sourceName}'"

def withProjection (names : Definitions) (index : Slices.Index) (q : CheckedProc)
    (read : Proc → (String → Option String) → Result (Option Authored)) : Result (Option Authored) := do
  let some b := index[q.decl.name]? | read q.decl (names.member q.decl)
  let some orig := b.original? | return some (.framed {
    signature := default,body := {tokens := #[]},slice? := some b,params := b.worker.params})
  match ← read orig b.resolve with
  | some (.framed s) => return some (.framed {s with slice? := some b})
  | none => return none
  | _ => throw "expected a framed slice worker"

def fileTables (files : Source.Files) (p : Checked) : Tables.Pool :=
  {names := Definitions.index p, modules := Thunk.mk fun _ => files.modules}

/-- Restore captured lexical source once per queried module. -/
def fileCatalog (files : Source.Files) (p : Checked) : Catalog :=
  let tables := fileTables files p
  let names := tables.names
  let modules := tables.modules
  let layouts := Thunk.mk fun _ => modules.get.bind (frameLayouts p tables)
  let children := Thunk.mk fun _ => do
    if !p.procs.any (fun q => !q.decl.childWindows.isEmpty) then return {}
    Slices.index (← Frontend.declarations (← modules.get)).program
  let values := files.surfaceModules.map fun file _ => Thunk.mk fun _ => moduleSources files names file
  let mixed := files.frames.map fun file _ => Thunk.mk fun _ => mixedSources files names file
  Catalog.ofProgram p (tables := tables) fun proc => do
    if ← declaredProvider layouts names p proc then return none
    if Frame.providerForwarder p proc then return none
    let origin := proc.decl.origin
    let scope := files.names.getD origin {}
    withProjection names (← children.get) proc fun target lookup => do
      let resolve := lookup ∘ scope.symbol
      if let some module := values[origin]? then
        let some c := (← module.get) target.name | missing
        return some (.value c)
      let imports := files.frameImports.getD origin {}
      if let some unit := files.frames[origin]? then
        let env := imports.includeProvider (← Source.FrameInterface.ofModule unit.unit)
        if let some source ← frameSource layouts env unit origin target scope.types resolve then return some source
        let some module := mixed[origin]? | missing
        let some c := (← module.get) target.name | missing
        return some (.value c)
      let some src := files.texts.lookup origin | return none
      let prepared := files.preparedFrames.getD origin {}
      if prepared.headers.isEmpty && !Source.hasEmbedded src then return none
      let env := imports.includeProvider prepared.localScope
      directSource layouts env origin target (.ofFile src prepared scope imports.tables) resolve

/-- Keep the client's admitted lexical types and provider call plans.
    Workers from the library still use their own defining files. -/
def clientCatalog (files : Source.Files) (front : Surface.Frontend) (p : Checked) : Result Catalog := do
  let origin := front.graph.modules[0]!.path
  let resolve := (Definitions.index p).resolve origin
  let (layouts,_) ← front.physical
  let values := valueSources front.toPipeline layouts resolve
  let provider := fileCatalog files p
  return Catalog.ofProgram p (tables := provider.tables) fun q => do
    if q.decl.origin != origin then return ← provider q.decl.name
    if let some units := front.operations then
      let u ← units.member q.decl.sourceName
      let d ← Frame.operation u origin
      return some (.framed {signature := d.procedure.get!.frame,body := {tokens := #[]},
                            declaration := d,operation? := some u,resolve})
    let some c := values q.decl.name | missing
    return some (.value c)

def fileSources (files : Source.Files) (p : Checked) : Sources :=
  (fileCatalog files p).retained

def packageSource (layouts : Thunk (Result Layouts))
    (a : Package.Admitted) (q : CheckedProc) (target : Proc) (resolve : String → Option String) : Result (Option Authored) := do
  let env := a.sources.lexical.getD q.decl.origin {}
  let inModule := fun (ctx : Surface.Package.Names) name => do
    let target ← (ctx.resolve ((Surface.Site.atPosition 0 0).token name)).toOption
    resolve target.text
  if let some captured := a.sources.direct[q.decl.origin]? then
    if let some ctx := captured.owner? then
      return ← directSource layouts env q.decl.origin target captured (inModule ctx ∘ captured.names.symbol)
    return ← directSource layouts env q.decl.origin target captured (resolve ∘ captured.names.symbol)
  let some index := a.sources.index? | return none
  let checked : Surface.CheckedModule := {types := index.types,functions := index.functions}
  let values := valueSources ⟨#[],checked,index.providers,index.ownership⟩ index.layouts resolve
  if let some c := values target.name then return some (.value c)
  for file in index.units do
    let some unit := file.framed | continue
    let some info := a.sources.infos.find? (·.disk == file.disk) | continue
    let ctx ← info.names a.sources.scope
    if q.decl.origin != ctx.owner.package ++ "/" ++ file.disk then continue
    let ctx := {ctx with privateNames := a.sources.privateNames.getD file.disk {}}
    let some definition ← frameSource layouts env unit q.decl.origin target ctx.typeNames (inModule ctx) | missing
    return some definition
  return none

private def packageSlices (a : Package.Admitted) : Result Slices.Index := do
  let some (identity,deps) := a.sliceImports? | return {}
  let imports ← Package.coalesce deps
  let (decls,_) ← Frontend.packageDeclarations a.modules imports.headers
  Slices.index decls.program (imports.members.map (·.signature)) imports.slices identity

def packageCatalog (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Catalog :=
  let names := Definitions.index p
  let admitted := sources.flatMap (·.modules)
  let tables : Tables.Pool := {names,modules := Thunk.pure (.ok admitted)}
  let layouts := Thunk.mk fun _ => frameLayouts p tables <|
    admitted ++ (units.flatMap (·.headers)).filter fun m =>
      !sources.any (fun a => a.modules.any (·.file == m.file))
  let packages := sources.map fun a => (a,Thunk.mk fun _ => packageSlices a)
  Catalog.ofProgram p (tables := tables) fun q => do
    let some (a,children) := packages.find? (fun unit =>
      unit.1.product.image.members.any (·.signature.name == q.decl.name)) | return none
    if ← declaredProvider layouts names p q then return none
    if Frame.providerForwarder p q then return none
    withProjection names (← children.get) q (packageSource layouts a q)

def packageSources (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Sources :=
  (packageCatalog sources p units).retained

private def word := Surface.Ty.named "(unsigned word)"
private def surfaceType : Ty → Option Surface.Ty
  | .word => some word | .bytes => some (.view .bytes)
  | .mutbytes => some (.view .mutableBytes) | _ => none

/-- Read straight-line logical assignments and returns in the framed
    place scope. Each assignment introduces its place for subsequent
    expressions, including names reserved in the brace grammar. -/
private def expressionRows (places : List String) (tokens : Array Surface.Token) :
    Option (Array Surface.Stmt) := do
  let mut ctx : Framed.SyntaxContext := {path := "<frame>", logical := true, places := .ofList places}
  let mut body := #[]
  for row in ← Framed.block tokens do
    let .statement words _ := row | none
    match ← (Framed.Statement.parse ctx words).toOption with
    | .assign token fresh e =>
      let stmt := if fresh || !ctx.places.contains token.text then Surface.Stmt.bind token none e
        else .assign token e
      body := body.push stmt
      ctx := {ctx with places := ctx.places.insert token.text}
    | .returnValues true [e] =>
      let head ← words.head?
      body := body.push (.ret head.val.toSite (some e))
    | _ => none
  return body

/-- Interpret word-valued logical returns with the arithmetic mode at the
    defining site, including a local override of the enclosing file. -/
def Frame.Source.expression (s : Frame.Source) (input : Checked) : Result Expression.Source := do
  if s.enclosing.isSome then throw "lifted commands must be read in their enclosing scope"
  let some logical := s.body.logical | throw "requires a logical expression"
  let ps ← s.ports
  let some result := ps.getLast? | throw "requires one word result"
  unless result.ty == Ty.word && !result.entry && result.yes && !result.no &&
        logical.success == [result.name] && logical.failure.isEmpty do throw "requires one fresh success word"
  let params ← ps.dropLast.mapM fun a => do
    let some ty := surfaceType a.ty | throw "unsupported framed input"
    unless a.entry && a.yes && a.no && a.roots.isNone do throw "requires retained inputs"
    pure (a.name,ty)
  let parser := do
    let stmts ← Surface.block
    Surface.expect "<eof>"
    pure stmts
  let stmts ← match Surface.Pass.finish parser {path := "<frame>", tokens := s.body.tokens} with
    | .ok (stmts, _) => pure stmts
    | .error err =>
      let some body := expressionRows (ps.map (·.name)) s.body.tokens | throw err
      pure body
  let f : Surface.CheckedFunction := {
    path := "", params := params.toArray, result := word
    decl := {name := default,isPublic := true,value := .function {body := .statements stmts}}}
  let mut types : Surface.TypeEnv := {domains := Std.HashMap.ofList [(word.spelling,⟨0,2^64-1⟩)]}
  let mut names := {}
  for token in s.body.tokens do
    let some target := s.resolve token.text | continue
    let some q := input.findProc? target | continue
    let some out := q.decl.args.getLast? | continue
    if out.ty != Ty.word || out.live then continue
    let args := q.decl.args.dropLast
    let some params := args.mapM (fun a => (surfaceType a.ty).map (a.name,·)) | continue
    types := {types with signatures := types.signatures.insert token.text {result := word,params := params.toArray}}
    names := names.insert token.text target
  return {types,fn := f,names,frame? := some s.signature,wrapping := logical.arithmetic.word == .wrapping}

def Expression.Source.concrete (c : Expression.Source) (named : Selection.Names) : Expression.Source :=
  if named.isEmpty then c else
    let names := c.names.fold (fun m key n =>
      match Selection.symbolOf named ⟨n,[]⟩ with
      | some symbol => m.insert key symbol
      | none => m) {}
    {c with names}

open Core.Reference FrameOccupancy in
theorem Expression.Certificate.returned {i : Nat} {f : Link.Place} (cert : Certificate c q)
    (actual : Composition.Returned q.decl args ok slots)
    (header : Expression.formals c = .ok fields) (field : fields[i]? = some f) :
    slots[i]?.join.isSome = (if ok then f.success else f.refusal) := by
  rw [cert.frame] at header
  cases header
  have inside := (List.getElem?_eq_some_iff.mp field).1
  have bound : i < q.decl.args.length := Nat.lt_of_lt_of_le inside (by simp [Nat.min_le_left])
  rw [List.getElem?_take_of_lt bound, Link.places, List.getElem?_map] at field
  simp only [Proc.slots,List.getElem?_append_left bound,Option.map_eq_some'] at field
  obtain ⟨slot,get,rfl⟩ := field
  have h := actual.present i slot get
  cases ok <;> simpa using h

end Vive.Compiler.Correspondence
