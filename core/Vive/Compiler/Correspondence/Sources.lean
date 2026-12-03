-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Values
import Vive.Compiler.Correspondence.Control
import Vive.Compiler.Correspondence.Tables.Source
import Vive.Compiler.Correspondence.Definitions
import Vive.Compiler.Correspondence.Framed.Phrases
import Vive.Compiler.Package.Load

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

/-- A helper reuses its parent's retained lexical body. Its declaration
    and frame belong to the helper returned by elaborating that body. -/
def lifted (file proc : String) (s : Frame.Source) : Result (Option Authored) := do
  unless s.body.tokens.any (·.text == "fn") do return none
  (← s.elaborate file).helpers.findSomeM? (select proc s)
where
  select (proc : String) (s : Frame.Source) (helper : Source.Declaration) : Result (Option Authored) := do
    let some callee := helper.procedure | return none
    let sig ← declaredProc callee.name
    if s.resolve sig.name != some proc then return none
    let child := {s with enclosing := some (s.declaration,s.signature)
                         declaration := helper, signature := callee.frame, params := sig.params}
    return some (.framed child)

def frameSource (layouts : Thunk (Result Layouts)) (environment : Source.FrameInterface) (unit : Surface.Frame.Pending) (file proc : String)
    (types : Surface.Frame.TypeNames) (resolve : String → Option String) : Result (Option Authored) := do
  let mut scopes := []
  for d in unit.unit.declarations do
    let some f := d.procedure | continue
    let sig ← declaredProc f.name
    let some body := unit.bodies[(d.header.number,d.header.column)]? | continue
    let source : Frame.Source := {signature := f.frame,body,types,resolve,params := sig.params,declaration := d,environment}
    if resolve sig.name == some proc then return some (.framed (← bindLayouts layouts file source))
    if body.tokens.any (·.text == "fn") then scopes := source :: scopes
  for s in scopes do
    if let some child ← lifted file proc (← bindLayouts layouts file s) then return some child
  return none

namespace LogicalSource

abbrev Header := Surface.Frame.Logical.Header

/-- Declarations and defaults visible just before a logical header. -/
structure Scope where
  arithmetic : Source.WordArithmetic
  imports : List Vive.Std.Library
  shapes : Surface.Frame.RecordShapes
  defaults : Surface.Frame.PlaceTypes
  qualifier : String

def preceding (schemas : Thunk (Result Layouts)) (environment : Source.FrameInterface)
    (file : String) (prior : Array Source.Rows.Row) : Result Scope := do
  let mut arithmetic := Source.WordArithmetic.checked
  let mut imports := []
  let variants := (← schemas.get).privateVariants.getD file []
  let mut shapes := variants.foldl Surface.Frame.RecordShapes.add environment.shapes
  let mut defaults := {}
  let mut qualifier := ""
  for row in prior do
    let text := row.slice.toString
    match text.trim with
    | "arithmetic checked" => arithmetic := .checked
    | "arithmetic wrapping" => arithmetic := .wrapping
    | _ => pure ()
    -- The header inventory exposes public shapes. Earlier private
    -- records are also visible inside the file that defines them.
    if !text.isEmpty && !text.front.isWhitespace && text.front != '#' then
      let header : Source.Line := ⟨row.number,Source.lineTokens row.slice,some file,1⟩
      let words := (environment.calls.nominals.declaration {header}).words
      shapes := shapes.add words
      if let ["import",library] := words then
        if let .ok lib := Vive.Std.Library.resolve library then imports := lib :: imports
    if text.startsWith "places " || text.startsWith "places:" then
      defaults ← Surface.Frame.Logical.placeTypes file row.number text defaults
    if text.trimRight == "namespace" then qualifier := ""
    if text.startsWith "namespace " then qualifier := (text.drop 10).trim ++ "_"
  return ⟨arithmetic,imports,shapes,defaults,qualifier⟩

/-- The retained inventory is keyed by one-based physical line numbers. -/
def row? (rows : Array Source.Rows.Row) : Nat → Option Source.Rows.Row
  | 0 => none
  | n+1 => rows[n]?

def candidate (schemas : Thunk (Result Layouts)) (environment : Source.FrameInterface)
    (file proc : String) (captured : Surface.Package.FramedText) (resolve : String → Option String)
    (rows : Array Source.Rows.Row) (own : Bool) (item : Nat × Header) : Result (Option Authored) := do
  let (line,h) := item
  let some d := h.declaration.procedure | return none
  let sig ← declaredProc d.name
  if h.declaration.words.head? == some "foreign" then return none
  let some row := row? rows line | return none
  let body := (Source.Rows.indented row).1
  if !own && (body.splitOn "fn").length ≤ 1 then return none
  let tokens ← h.body file body (row.number+1) environment.codes
  let scope ← preceding schemas environment file (rows.extract 0 (line-1))
  let logical ← h.exits scope.arithmetic scope.qualifier
  let source : Frame.Source := {
    signature := d.frame,body := ⟨tokens,logical⟩,types := captured.names.types,resolve,params := sig.params
    expansion := captured.expansion
    declaration := h.declaration,environment := {environment with shapes := scope.shapes}
    defaults := scope.defaults,imports := scope.imports}
  let source ← bindLayouts schemas file source
  if own then return some (.framed source)
  lifted file proc source

def targets (resolve : String → Option String) (proc : String) (item : Nat × Header) :=
  item.2.declaration.procedure.any fun d => resolve (Source.Targets.name d.name) == some proc

/-- Prefer the named header. Otherwise search the enclosing bodies
    for the helper whose resolved name matches the requested worker. -/
def find (schemas : Thunk (Result Layouts)) (environment : Source.FrameInterface)
    (file proc : String) (captured : Surface.Package.FramedText)
    (resolve : String → Option String) : Result (Option Authored) :=
  let environment := {environment with tables := captured.tables}
  let headers := captured.headers.toList
  let read := candidate schemas environment file proc captured resolve (Source.Rows.all captured.text)
  match headers.find? (targets resolve proc) with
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
private def valueSources (front : Surface.Pipeline) (layouts : Std.HashMap String Surface.ProcedureLayout)
    (resolve : String → Option String) : ValueSources := Id.run do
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
  let extra := Thunk.mk fun _ => adapters result
  return fun n => result[n]?.orElse fun _ => extra.get[n]?

/-- A physical declaration can enclose either Surface language. Ask
    the source loader for the block before it emits any instructions. -/
def directSource (schemas : Thunk (Result Layouts)) (environment : Source.FrameInterface)
    (file proc : String) (captured : Surface.Package.FramedText)
    (resolve : String → Option String) : Result (Option Authored) := do
  if let some body ← LogicalSource.find schemas environment file proc captured resolve then return some body
  unless Source.hasEmbedded captured.text do return none
  let env := {environment with tables := captured.tables}
  let (unit,blocks) ← Source.embeddedBodies captured.text file env
  for (d,tokens,shapes) in blocks.frames do
    let p := d.procedure.get!
    let sig ← declaredProc p.name
    if resolve sig.name == some proc then
      let imports := unit.imports.filterMap fun i => (Vive.Std.Library.resolve i).toOption
      let source : Frame.Source := {
        signature := p.frame,body := ⟨tokens,none⟩,params := sig.params
        expansion := captured.expansion
        declaration := d,types := captured.names.types,environment := {env with shapes},imports,resolve}
      return some (.framed (← bindLayouts schemas file source))
  if blocks.values.isEmpty then return none
  let bodies ← Surface.mapFramedValues file unit.declarations blocks.values env.calls
    fun _ types fn _ layouts => pure (types,fn,layouts)
  let some (types,_,layouts) := bodies[0]? | return none
  let checked : Surface.CheckedModule := {types,functions := bodies.map (·.2.1)}
  return (valueSources ⟨#[],checked,{},#[]⟩ layouts resolve proc).map fun s =>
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

private def environment (shared own : Source.FrameInterface) : Source.FrameInterface :=
  {shared with calls := shared.calls.withLocals own.calls
               codes := shared.codes.includeDirect own.codes
               shapes := shared.shapes.insertMany own.shapes.toList
               tables := shared.tables.insertMany own.tables.toList}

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
    (read : String → (String → Option String) → Result (Option Authored)) : Result (Option Authored) := do
  let some b := index[q.decl.name]? | read q.decl.name (names.member q.decl)
  let some orig := b.original? | return some (.framed {
    signature := default,body := ⟨#[],none⟩,slice? := some b,params := b.worker.params})
  match ← read orig.name b.resolve with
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
    withProjection names (← children.get) proc fun n lookup => do
      let resolve := lookup ∘ scope.symbol
      if let some module := values[origin]? then
        let some c := (← module.get) n | missing
        return some (.value c)
      let imports := files.frameImports.getD origin {}
      if let some unit := files.frames[origin]? then
        let env := environment imports (← Source.FrameInterface.ofModule unit.unit)
        if let some source ← frameSource layouts env unit origin n scope.types resolve then return some source
        let some module := mixed[origin]? | missing
        let some c := (← module.get) n | missing
        return some (.value c)
      let some src := files.texts.lookup origin | return none
      let prepared := files.preparedFrames.getD origin {}
      if prepared.headers.isEmpty && !Source.hasEmbedded src then return none
      let env := environment imports prepared.scope
      directSource layouts env origin n (.ofFile src prepared scope imports.tables) resolve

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
      return some (.framed {signature := d.procedure.get!.frame,body := ⟨#[],none⟩,
                            declaration := d,operation? := some u,resolve})
    let some c := values q.decl.name | missing
    return some (.value c)

def fileSources (files : Source.Files) (p : Checked) : Sources :=
  (fileCatalog files p).retained

/-- Rebuild only the lexical vocabulary. Worker bodies and resolved PCs
    from the linked image are never a source of expression or control syntax. -/
private def vocabulary (units : List Package.Unit) :
    Result (Source.FrameInterface × Std.HashMap String Source.FrameInterface) := do
  let mut shared : Source.FrameInterface := {}
  let mut files := {}
  for u in units do
    for m in u.headers do
      let own ← Source.FrameInterface.ofModule m
      let calls := {own.calls with directImports := .ofList m.dependencies}
      files := files.insert (m.file.getD "") {own with calls}
      shared := {environment shared own with calls := shared.calls.publish own.calls}
  return ({shared with calls := shared.calls.bindAliases}, files)

def packageSource (layouts : Thunk (Result Layouts)) (v : Source.FrameInterface × Std.HashMap String Source.FrameInterface)
    (a : Package.Admitted) (q : CheckedProc) (n : String) (resolve : String → Option String) : Result (Option Authored) := do
  let own := v.2.getD q.decl.origin {}
  let shared := {v.1 with calls := {v.1.calls with directImports := own.calls.directImports}}
  let env := environment shared own
  let inModule := fun (ctx : Surface.Package.Names) name => do
    let target ← (ctx.resolve ((Surface.Site.atPosition 0 0).token name)).toOption
    resolve target.text
  if let some captured := a.sources.direct[q.decl.origin]? then
    if let some ctx := captured.owner? then
      let calls := a.sources.frameScope ctx v.1.calls env.calls
      return ← directSource layouts {env with calls} q.decl.origin n captured (inModule ctx ∘ captured.names.symbol)
    return ← directSource layouts env q.decl.origin n captured (resolve ∘ captured.names.symbol)
  let some index := a.sources.index? | return none
  let checked : Surface.CheckedModule := {types := index.types,functions := index.functions}
  let values := valueSources ⟨#[],checked,index.providers,index.ownership⟩ index.layouts resolve
  if let some c := values n then return some (.value c)
  for file in index.units do
    let some unit := file.framed | continue
    let some info := a.sources.infos.find? (·.disk == file.disk) | continue
    let ctx ← info.names a.sources.scope
    if q.decl.origin != ctx.owner.package ++ "/" ++ file.disk then continue
    let ctx := {ctx with privateNames := a.sources.privateNames.getD file.disk {}}
    let calls := a.sources.frameScope ctx v.1.calls env.calls
    let some definition ← frameSource layouts {env with calls} unit q.decl.origin n ctx.typeNames (inModule ctx) | missing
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
  let vocab := Thunk.mk fun _ => vocabulary units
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
    withProjection names (← children.get) q (packageSource layouts (← vocab.get) a q)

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
  let mut ctx : Framed.SyntaxContext := ⟨"<frame>", true, .ofList places⟩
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
  return {types,fn := f,names,frame? := some s.signature,wrapping := logical.arithmetic == .wrapping}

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
  cases ok <;> exact h

end Vive.Compiler.Correspondence
