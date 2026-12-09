-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Placement
import Vive.Core.Native.BoundWorkerPlan

/-! Build each selected worker or host recipe, retaining the bodies
    and boundary facts read while planning that unit. -/
namespace Vive.Compiler.Package
open Core Lean

/-- Original checked code used only to compute a table. -/
structure Initializers where
  bodies : List Body
  records : List Record
  deriving ToJson, FromJson

/-- A native object owns its entry and local callees. Calls to other objects
    use their declared worker ABI. -/
structure Recipe where
  symbol : String
  root : String
  host : Bool
  freshBanks : Bool
  /-- Transitive ABI flags of the concrete root, before selecting local bodies. -/
  flags : Nat
  optimize : Bool
  debugDirs? : Option (List (String × String)) := none
  runtime : Bool
  bodies : List Body
  records : List Record
  /-- Editors of the local definitions, in inlineBodies for an embedded header. -/
  residents : List (String × ResidentCall)
  effects : List (String × CallSummary)
  imports : List String
  entryRanges : List WordContract := []
  callSite : Bool := false
  boundCall : Option (List Nat) := none
  boundEntries : List BoundEntry := []
  directEntry? : Option LinkedWorker := none
  directCalls : List String := []
  literalReads : List (String × Native.TableShape) := []
  rowImages : List (String × Native.RowImage) := []
  inlineBodies : List Body := []
  initializers? : Option Initializers := none
  stateTypes : List Ty := []
  deriving ToJson, FromJson

structure UnitReads where
  bodies : List String
  boundaries : List String
  prices : List String := []
  frames : List (String × List Nat) := []
  /-- This sole host owns its worker independently of the shape of the body. -/
  ownsEntry : Bool := false
  /-- All eligible workers are opened under the common file policy. -/
  localCopies : Bool := false
  /-- A worker that cannot be substituted into its callers records the
      ordered calls and substitutions of its own opened definition. -/
  opened? : Option (List String × List String) := none
  deriving ToJson

structure LinkPlan where
  units : List Recipe
  reads : List String
  nodes : List (String × Node)
  facts : List (String × Boundary)
  uses : List (String × UnitReads)
  specialized : Bool
  bankRoots : List String
  singleUses : List String
  deriving ToJson

private def requiredRecords (records : List Record) (types : List Ty) :=
  let required := Std.HashSet.ofList ((types.filterMap fun | .named n _ => some n | _ => none) ++
    (HostView.schema records types).map (·.name))
  records.filter (required.contains ·.name)

def recordsFor (program : Checked) (roots : List Ty) : Result (List Record) := do
  return requiredRecords program.records (← Native.reachableTypes program roots)

abbrev Placement.unitRecords (layout : Placement) := recordsFor layout.workers.graph

private def recordsIndexed (layout : Placement) (roots : List Ty) : Result (List Record) := do
  let types := (← Analysis.Postorder.ofRoots roots layout.types.val).1
  return requiredRecords layout.workers.graph.records types

@[csimp] private theorem recordsAt_eq : Placement.unitRecords = recordsIndexed := by
  funext l roots
  unfold Placement.unitRecords recordsFor Native.reachableTypes recordsIndexed
  rw [l.types.property]
  simp only [bind_assoc, pure_bind]

structure RecipeOptions where
  summaries : Std.HashMap String CallSummary
  optimize : Bool
  debugDirs? : Option (List (String × String))
  separate : Std.HashSet String := {}

abbrev RecipeOptions.external (o : RecipeOptions) := externalWorker o.separate

def RecipeOptions.inlineCalls (options : RecipeOptions) := options.optimize && options.debugDirs?.isNone

/-- How the unit reads a dependency. A boundary resolves to the linked
    signature. An opened definition may also import callees into its body. -/
inductive Access where
  | signature (watch : Bool)
  | definition (copied : Bool) (imports : List String)

structure Part where
  name : String
  body : Body
  targets : List String
  effects : Option CallSummary
  access : Access

def Placement.localImports (layout : Placement) (member : String) :=
  (layout.localRoots.contains member || layout.headerWorkers.contains member) && layout.convention.fresh member

/-- The part of an opened definition that can be shared across units.
    Discard the temporary SSA graph after packing the rechecked frame. -/
structure Definition where
  body : Body
  targets : List String
  imports : List String

def Placement.definition (l : Placement) (o : RecipeOptions) (origin n : String) : Definition :=
  let q := l.workers.byName[n]!
  let table? := if l.convention.hostOnly then literalWorker? else fun _ => none
  let (body,imports) := if o.inlineCalls then
    Optimizer.ImportBody.atCalls l.importSources q (o.external origin) table? else (q,[])
  ⟨Body.pack body,l.dependencies body,imports⟩

abbrev Parts := Std.HashSet String → String → String → Part

def Placement.partFrom (layout : Placement) (options : RecipeOptions)
    (read : String → String → Definition) (copies : Std.HashSet String) (member n : String) : Part :=
  let q := layout.workers.byName[n]!
  let origin := layout.workers.byName[member]!.decl.origin
  let shared := n != member && layout.boundaries.contains n
  if shared && (!copies.contains n || options.external origin q) then
    let fact := layout.facts.read n
    -- A byte-view leaf can become profitable to inline without changing its ABI.
    -- A separate definition cannot. Public linkage can hide the source origin.
    let watch := (options.inlineCalls && q.decl.args.any (·.ty.isByteView) &&
        (q.decl.linkageOrigin.isSome || !options.external origin q)) ||
      (options.optimize && layout.localImports member && q.decl.cold)
    ⟨n,fact.body,[],some fact.effects,.signature watch⟩
  else
    let defn := read origin n
    let effects := match defn.body.decl.nativeLeaf with
      | some (.linked w) => some ((options.summaries[w.symbol]?).getD (CallSummary.unknown q.decl.args.length))
      | _ => none
    ⟨n,defn.body,defn.targets,effects,.definition shared defn.imports⟩

abbrev Placement.part (l : Placement) (o : RecipeOptions) : Parts :=
  l.partFrom o (l.definition o)

/-- Only a separately compiled file can give its own callers a different
    view of a callee. All ordinary files see the same exclusions. -/
private theorem external_eq (o : RecipeOptions) (a b : String)
    (same : a = b ∨ (o.separate.contains a = false ∧ o.separate.contains b = false)) :
    o.external a = o.external b := by
  rcases same with rfl | ⟨ha,hb⟩
  · rfl
  funext q
  by_cases e : q.decl.origin = a
  · simp [RecipeOptions.external,externalWorker,e,ha]
  by_cases f : q.decl.origin = b
  · simp [RecipeOptions.external,externalWorker,f,hb]
  simp [RecipeOptions.external,externalWorker,bne_iff_ne.mpr e,bne_iff_ne.mpr f]

/-- At most one lazy definition per worker. Different policies read the
    original source directly. They never share across an import boundary. -/
private def indexedDefinitions (l : Placement) (o : RecipeOptions) :
    {read : String → String → Definition // read = l.definition o} := Id.run do
  let home := fun n => l.workers.byName[n]!.decl.origin
  let cell := fun n => {d : Definition // d = l.definition o (home n) n}
  let index := l.workers.graph.procs.foldl (init := ({} : Std.DHashMap String fun n => Thunk (cell n))) fun acc q =>
    let n := q.decl.name
    acc.insert n (Thunk.mk fun _ => ⟨l.definition o (home n) n,rfl⟩)
  let read (origin n : String) : {d : Definition // d = l.definition o origin n} := Id.run do
    if h : origin = home n ∨ (o.separate.contains origin = false ∧ o.separate.contains (home n) = false) then
      if let some d := index.get? n then
        return ⟨d.get.val,by rw [d.get.property]; simp only [Placement.definition,external_eq o _ _ h]⟩
    return ⟨l.definition o origin n,rfl⟩
  return ⟨fun origin n => (read origin n).val,funext fun origin => funext fun n => (read origin n).property⟩

def Part.initializer? (part : Part) : Option String :=
  if part.body.decl.tabulate.isSome && part.body.decl.nativeLeaf.isNone then some part.name else none

structure UnitContent where
  tables : List String := []
  bodies : Array Body := #[]
  effects : List (String × CallSummary) := []
  imports : List String := []
  reads : Std.HashSet String := {}
  contacts : Std.HashSet String := {}

def UnitContent.add (out : UnitContent) (part : Part) : UnitContent :=
  -- Release the previous row so the body array and both sets can grow in place.
  let ⟨tables,bodies,effects,imports,reads,contacts⟩ := out
  let n := part.name
  let tables := part.initializer?.toList ++ tables
  let bodies := bodies.push part.body
  let effects := match part.effects with
    | some summary => (n,summary) :: effects
    | none => effects
  match part.access with
  | .signature watch =>
    {tables, bodies, effects, imports, contacts := contacts.insert n,
     reads := if watch then reads.insert n else reads}
  | .definition copied extra =>
    {tables, bodies, effects, contacts, reads := (reads.insert n).insertMany extra,
     imports := extra ++ (if copied then n :: imports else imports)}

def Placement.copies (layout : Placement) (optimize : Bool) (member : String) : Std.HashSet String × ImportReads :=
  if optimize && layout.localImports member then (layout.localCopies.get, {})
  else if optimize then
    (loopBodies layout.workers.byName layout.dependencies (layout.prices.getD · none)
      (fun n => (layout.facts.read n).scalarWorker) layout.boundaries member
      (fun n => layout.images[n]?.any (·.complete))
      ⟨layout.singleUses.index, fun n => layout.localCopies.get.contains n⟩).run {}
  else ({}, {})

def gatherParts (parts : Parts) (copies : Std.HashSet String)
    (reads : ImportReads) (member : String) :=
  Analysis.Reachable.foldFromRoots [member] (parts copies member)
    (fun part => .ok part.targets) UnitContent.add {reads := reads.bodies}

abbrev Placement.gather (layout : Placement) (options : RecipeOptions) :=
  gatherParts (layout.part options)

/-- Use the same checked ABI at both ends of a selected source call.
    Packed objects can outlive this link and keep the archive convention. -/
def Placement.sourceLinks (layout : Placement) (separate : Std.HashSet String)
    (member : String) (contacts : List String) : Option LinkedWorker × List String :=
  if separate.isEmpty || !layout.convention.hostOnly then (none,[]) else
  let entry := if separate.contains member then
    match (layout.facts.read member).body.decl.nativeLeaf with
    | some (.linked w) => some w.toLinkedWorker
    | _ => none
    else none
  (entry,contacts.filter separate.contains)

def Placement.frameTarget? (layout : Placement) (name : String) : Option (String × LinkedWorker) := do
  let decl := (layout.facts.read name).body.decl
  let some (.linked link) := decl.nativeLeaf | none
  guard (Native.BoundWorker.eligible link.toLinkedWorker decl.args.length)
  return (name,link.toLinkedWorker)

def Placement.frameCaller? (layout : Placement) (targets : Std.HashMap String LinkedWorker)
    (body : Body) : Option Native.BoundWorker.Caller := do
  let name := body.decl.name
  guard (body.decl.nativeLeaf.isNone || targets.contains name)
  return {proc := layout.workers.byName[name]!, values := .ofList (layout.retained.getD name []),
          edit? := layout.editors[name]?}

/-- Propose a layout only for a repeated call that reaches a wide source
    boundary in this recipe. Only opened definitions can forward a call. -/
def Placement.frameUses (layout : Placement) (bodies : List Body) (direct : List String) :=
  let targets := direct.filterMap layout.frameTarget?
  if targets.isEmpty then [] else
  let lookup := Std.HashMap.ofList targets
  let callers := bodies.filterMap (layout.frameCaller? lookup)
  (Native.BoundWorker.sites callers (lookup[·]?)).map fun site =>
    (site.route.worker.symbol,site.route.fields.positions)

/-- Reuse the table in its provider's object. A recipe depends on the
    bounds and element type. Value edits recompile the provider. -/
def Placement.literalReads (layout : Placement) (options : RecipeOptions) (contacts : List String)
    (owner? : Option String := none) : List (String × Native.TableShape) := Id.run do
  -- A packed reader can later link to a different source definition.
  unless options.inlineCalls && layout.convention.hostOnly do return []
  let reads := contacts.filterMap fun n => (layout.facts.read n).literal?.map (n,·)
  let some owner := owner? | return reads
  let some table := literalWorker? layout.workers.byName[owner]! | return reads
  return (owner,Native.TableShape.ofTable table) :: reads

def Placement.rowImages (layout : Placement) (bodies : List Body) :=
  if layout.images.isEmpty then [] else
    bodies.filterMap fun b => layout.images[b.decl.name]?.map (b.decl.name,·)

/-- The fallback uses ordinary worker placement. The table reads the
    checked instructions of every initializer and its callees, even if a
    call has been inlined or placed in a separate native object. -/
def Placement.initializerNames (l : Placement) (roots : List String) : Result (List String) :=
  if roots.isEmpty then .ok []
  else Analysis.Reachable.reachableFromRoots roots fun n => .ok (l.dependencies l.workers.byName[n]!)

abbrev Placement.catalog (l : Placement) :=
  deferredIndex fun _ => HostView.Schema.catalog l.workers.graph.records

def Placement.initializers? (l : Placement) (names : List String)
    (catalog := l.catalog) : Option Initializers :=
  if names.isEmpty then none else
    let bodies := names.map fun n => Body.pack l.workers.byName[n]!
    let types := bodies.flatMap fun q => q.decl.slots.map (·.ty)
    let records := Admission.recordTerms catalog.get types
    some ⟨bodies,records⟩

/-- A surviving call rules out a leaf substitution. Tables require their
    original initializers, which can differ from the opened definition. -/
def Part.opened? (part : Part) : Option (List String × List String) := do
  let .definition _ imports := part.access | none
  guard (part.body.decl.nativeLeaf.isNone && part.body.decl.tabulate.isNone &&
    !part.targets.isEmpty && part.body.code.any (· matches .step (.call ..) ..))
  return (if imports.isEmpty then [] else part.targets,imports)

def workerFrom (layout : Placement) (options : RecipeOptions) (parts : Parts)
    (catalog : Thunk (Std.HashMap String Record)) (member : String) : Result (Recipe × UnitReads) := do
  let (copies,examined) := layout.copies options.optimize member
  let collected ← gatherParts parts copies examined member
  let content := collected.value
  let bodies := content.bodies.toList
  let records ← layout.unitRecords (bodies.flatMap fun q => q.decl.slots.map (·.ty))
  let residents := layout.workers.graph.residentEdits.filter (collected.members.contains ·.1)
  let initializers ← layout.initializerNames content.tables
  let reads := content.reads.insertMany initializers
  let prices := examined.prices.toList.filter (!reads.contains ·)
  let contacts := content.contacts.toList
  let direct := if options.optimize then layout.sourceLinks options.separate member contacts else (none,[])
  let recipe := {
    symbol := member, root := member, host := false, freshBanks := layout.convention.fresh member
    flags := layout.convention.flags.getD member 0
    stateTypes := (bodies.flatMap (fun q => Foreign.hostOwners records q.decl)).eraseDups
    initializers? := layout.initializers? initializers catalog
    boundEntries := layout.framesFor member
    directEntry? := direct.1
    directCalls := direct.2
    rowImages := layout.rowImages bodies
    literalReads := layout.literalReads options contacts (some member)
    optimize := options.optimize, debugDirs? := options.debugDirs?, runtime := layout.convention.runtime member
    bodies, records, residents, effects := content.effects, imports := content.imports.eraseDups : Recipe}
  let ownsEntry := !layout.boundaries.contains member && recipe.freshBanks &&
    (hostStateTypes layout.workers.graph.records layout.workers.byName[member]!.decl).isEmpty
  let ordinary := options.inlineCalls && !options.separate.contains layout.workers.byName[member]!.decl.origin
  let localCopies := ordinary && layout.localImports member
  let opened? := if ordinary && layout.boundaries.contains member then
    (parts copies member member).opened? else none
  return (recipe, {localCopies, opened?, bodies := reads.toList, boundaries := contacts, prices,
                   frames := layout.frameUses bodies direct.2, ownsEntry})

abbrev buildWorker (layout : Placement) (options : RecipeOptions) :=
  workerFrom layout options (layout.part options) layout.catalog

def headerType (g : Checked) (parameter : Bool) : Ty → Bool
  | .slots _ | .buf _ | .ref (.slots _) | .ref (.buf _) => true
  | .slice .bytes => true
  | .ref t =>
    plainValue g t || Foreign.isInterface g.records t ||
      (!parameter && Foreign.headerValue g.records t true) ||
      Foreign.admitsSnapshot g.records t || Foreign.admitsOwner g.records t
  | .slice t => plainValue g t || Foreign.isInterface g.records t
  | .view _ t => plainValue g t
  | t => t.isByteView || (if parameter then plainValue g t else Foreign.headerValue g.records t) ||
      Foreign.admitsSnapshot g.records t || Foreign.admitsOwner g.records t

def checkHeaderSlot (g : Checked) (context : String) (entry : Bool) (arity : Nat)
    (item : Slot × Nat) : Result _root_.Unit := do
  let (s,i) := item
  let formal := i < arity
  unless headerType g (entry && formal) s.ty do
    let slot := if formal then "parameter" else "local"
    let label := s.binding.elim s.name FormalBinding.name
    throw s!"{context} with {slot} '{label}' of type '{s.ty.spelling}'. Use repr C for plain boundary records or omit this export from native.inline"

/-- A header can hand an opaque store to a separately compiled worker.
    Its caller never needs the layout or disposer of an individual resident. -/
def Placement.headerLink (layout : Placement) (root n : String) : Bool :=
  n != root && layout.boundaries.contains n && layout.storeWorker n

def Placement.headerTargets (layout : Placement) (root n : String) : List String :=
  if layout.headerLink root n then [] else layout.dependencies layout.workers.byName[n]!

def Placement.headerSource (layout : Placement) (root n : String) : Body :=
  if layout.headerLink root n then (layout.facts.read n).body
  else Body.pack layout.workers.byName[n]!

def headerLinks (bodies : List Body) : List String :=
  bodies.filterMap fun b => if b.decl.nativeLeaf matches some (.linked _) then some b.decl.name else none

def Body.headerWorker (body : Body) := match body.decl.nativeLeaf with
  | some (.linked w) => !w.banks
  | _ => false

def Placement.headerBody (layout : Placement) (symbol root n : String) : Result Body := do
  let workers := layout.workers
  let member := workers.byName[n]!
  let body := layout.headerSource root n
  let proc := (workers.index.instances[n]?).map (·.name) |>.getD n
  let context := s!"{symbol} cannot inline '{proc}'"
  let supported := if layout.headerLink root n then body.headerWorker
    else member.decl.nativeLeaf.all (· matches .ambient _ | .assembly _ | .region .. | .indirect _ | .external _)
  unless supported do
    let reason := if layout.headerLink root n then "without a bank-free compiled worker" else "without a local implementation"
    throw s!"{context} {reason}. Omit this export from native.inline"
  unless body.headerStores do
    throw s!"{context} with direct slot storage operations. Forward the live store to a helper or omit this export from native.inline"
  body.decl.slots.zipIdx.forM (checkHeaderSlot workers.graph context (n == root) body.decl.args.length)
  unless !saves layout.closed member && (layout.convention.flags.getD n 0) &&& 12 == 0 do
    throw s!"{context} with stateful operations. Omit this export from native.inline"
  return body

def Placement.inlineBodies (layout : Placement) (entry : Export) : Result (List Body) := do
  if !entry.headerInline then return []
  let workers := layout.workers
  let root := workers.exportRoot entry
  let closure ← Analysis.Reachable.reachableFromRoots [root] fun n =>
    pure (layout.headerTargets root n)
  closure.mapM (layout.headerBody entry.symbol root)

def headerResidents (edits : List (String × ResidentCall)) (names : List String) :=
  if names.isEmpty then [] else
    let members := Std.HashSet.ofList names
    edits.filter (members.contains ·.1)

def headerStores (records : List Record) (root : Proc) (bodies : List Body) : List Ty :=
  let states := hostStateTypes records root
  if bodies.isEmpty then states
  else
    -- A fault between production and consumption can unwind a local owner.
    let transfers := bodies.flatMap fun b =>
      Foreign.hostOwners records b.decl ++ (b.decl.locals.map (·.ty)).filter Foreign.isStore
    let products := bodies.flatMap fun b => b.decl.slots.filterMap fun s =>
      if s.ty matches .named .. | .array .. then some s.ty else none
    let owners := Native.HostABI.Snapshot.privateOwners records products
    (states ++ transfers ++ owners).eraseDups

def buildWrapper (layout : Placement) (options : RecipeOptions) (entry : Export) : Result (Recipe × UnitReads) := do
  let root := layout.workers.exportRoot entry
  let q := layout.workers.byName[root]!
  -- A sole host can use the same definitions as its inline header. Sliced replans
  -- retain the global boundaries, even when other callers are out of view.
  let direct := !layout.boundaries.contains root
  let wrapper := if direct then Body.pack q else (layout.facts.read root).body
  let inlineBodies ← layout.inlineBodies entry
  let names := inlineBodies.map (·.decl.name)
  let inHeader := direct && entry.headerInline
  let bodies := if inHeader then inlineBodies else [wrapper]
  let included := if inHeader then inlineBodies else wrapper :: inlineBodies
  let types := included.flatMap fun b => b.decl.slots.map (·.ty)
  let records ← layout.unitRecords types
  let recipe := {
    symbol := entry.symbol, root, host := true, freshBanks := true
    flags := layout.convention.flags.getD root 0
    callSite := entry.callSite, boundCall := entry.boundCall
    boundEntries := if direct || (layout.framesFor root).isEmpty then [] else entry.boundEntry?.toList
    optimize := options.optimize, debugDirs? := options.debugDirs?, entryRanges := entry.entryRanges
    runtime := layout.convention.runtime root || q.decl.args.head?.any (·.ty == .owner)
    stateTypes := headerStores records wrapper.decl inlineBodies
    bodies, records, inlineBodies
    rowImages := layout.rowImages (if entry.headerInline then inlineBodies else [wrapper])
    literalReads := if direct then [] else layout.literalReads options [root]
    effects := if wrapper.decl.nativeLeaf.isSome then [(root,(layout.facts.read root).effects)] else []
    residents := headerResidents layout.workers.graph.residentEdits names, imports := [] : Recipe}
  let reads := if entry.headerInline then names else if direct then [root] else []
  return (recipe,{bodies := reads, boundaries := (if direct then [] else [root]) ++ headerLinks inlineBodies})

/-- Always respect the global boundary set when replanning a slice. -/
def Placement.hostDefinition (l : Placement) (entry : Export) : Bool :=
  let root := l.workers.exportRoot entry
  !entry.headerInline && !l.boundaries.contains root && l.workers.byName[root]!.decl.nativeLeaf.isNone

abbrev Produce (α : Type) := α → Result (Recipe × UnitReads)

def hostFrom (layout : Placement) (options : RecipeOptions) (build : Produce String)
    (entry : Export) : Result (Recipe × UnitReads) := do
  unless layout.hostDefinition entry do return ← buildWrapper layout options entry
  let root := layout.workers.exportRoot entry
  let q := layout.workers.byName[root]!
  let (worker,uses) ← build root
  return ({worker with
    symbol := entry.symbol, root, host := true, freshBanks := true
    callSite := entry.callSite, boundCall := entry.boundCall, boundEntries := []
    entryRanges := entry.entryRanges, stateTypes := (hostStateTypes worker.records q.decl ++ worker.stateTypes).eraseDups
    runtime := layout.convention.runtime root || q.decl.args.head?.any (·.ty == .owner)},uses)

abbrev buildHost (layout : Placement) (options : RecipeOptions) :=
  hostFrom layout options (buildWorker layout options)

def Placement.builders (l : Placement) (o : RecipeOptions) : Produce String × Produce Export :=
  (buildWorker l o,buildHost l o)

private def cachedBuilders (l : Placement) (o : RecipeOptions) : Produce String × Produce Export :=
  let worker := workerFrom l o (l.partFrom o (indexedDefinitions l o).val) l.catalog
  (worker,hostFrom l o worker)

@[csimp] private theorem builders_eq : Placement.builders = cachedBuilders := by
  funext l o
  simp only [cachedBuilders,(indexedDefinitions l o).property]
  rfl

structure Units where
  recipes : List Recipe := []
  uses : List (String × UnitReads) := []
  symbols : Std.HashSet String := {}

def Units.add (units : Units) (recipe : Recipe) (reads : UnitReads) : Result Units := do
  if recipe.host && units.symbols.contains recipe.symbol then throw s!"duplicate export symbol '{recipe.symbol}'"
  return ⟨recipe :: units.recipes,(recipe.symbol,reads) :: units.uses,units.symbols.insert recipe.symbol⟩

def Units.emit (units : Units) (items : List α) (produce : α → Result (Recipe × UnitReads)) : Result Units :=
  items.foldlM (fun out x => do
    let (recipe,reads) ← produce x
    out.add recipe reads) units

def Placement.hosts (layout : Placement) (exports : List Export) :=
  exports.filter fun entry => entry.host && wanted layout.mask entry.symbol

def Placement.link (layout : Placement) (exports : List Export) (options : RecipeOptions) : Result LinkPlan := do
  let builders := layout.builders options
  let outputs ← Units.emit {} layout.entries builders.1
  let outputs ← outputs.emit (layout.hosts exports) builders.2
  return {
    units := outputs.recipes, reads := layout.workers.reads, nodes := layout.nodes, uses := outputs.uses
    facts := layout.entries.map fun n => (n, layout.facts.read n)
    specialized := !layout.workers.named.isEmpty, bankRoots := layout.convention.bankRoots
    singleUses := layout.singleUses.names}

/-- An implicit drop needs a stable entry across object boundaries, including
    when a value escapes into an opaque host store. Only link reachable drops. -/
private def cleanupRoots (p : Checked) (roots : List String) : Result (List Export) := do
  unless p.records.any (fun r => (r.disposer.bind StorageProvider.worker?).isSome) do return []
  let some select := StorageProvider.required? p.records | return []
  let index := p.proceduresByName
  let edges := fun (inst : ProcInstance) => do
    let calls ← p.indexedCallees index inst
    let q := index[inst.name]!
    let bindings := q.decl.params.zip inst.types
    let storage ← select (q.decl.slots.map fun s => s.ty.subst bindings)
    let drops := storage.filterMap (·.2.callee?)
    return calls ++ drops.map fun n => (⟨n,[]⟩ : ProcInstance)
  let used ← ProcInstance.reachableFromRoots (roots.map fun n => ⟨n,[]⟩) edges
  let names := Std.HashSet.ofList (used.map (·.name))
  let targets := (p.records.filterMap fun r => r.disposer.bind StorageProvider.worker?).eraseDups
  return targets.filterMap fun name =>
    if names.contains name then some {name, symbol := StorageProvider.cleanupSymbol name} else none

def plan (program : Checked) (exports : List Export) (trusted : List String)
    (summaries : Std.HashMap String CallSummary := {}) (optimize := true)
    (objects : Std.HashMap String (List String) := {}) (archiveWorkers : Std.HashSet String := {})
    (debugDirs? : Option (List (String × String)) := none) (closed := false)
    (selection : Option Selection := none) (separate : Std.HashSet String := {}) : Result LinkPlan := do
  let options : RecipeOptions := ⟨summaries,optimize,debugDirs?,separate⟩
  let layout ← Placement.prepare program exports trusted summaries objects archiveWorkers closed selection separate options.inlineCalls
  layout.link exports options

structure LinkRequest where
  packages : List String
  exports : List Export
  trusted : List String := []
  optimize : Bool := true
  debugInfo : Option Bool := none
  sourceDirs : Option (List (String × String)) := none
  objectCalls : List (String × List String) := []
  executable : Option Bool := none
  archiveWorkers : List String := []
  separate : Option (List String) := none
  selection : Option Selection := none
  deriving FromJson

def LinkRequest.options (r : LinkRequest) (units : List Unit) : RecipeOptions :=
  let effects := (units.flatMap (·.members)).filterMap fun m => m.effects.map (m.abi.symbol,·)
  let directories := if r.debugInfo == some true then some (r.sourceDirs.getD []) else none
  ⟨.ofList effects,r.optimize,directories,.ofList (r.separate.getD [])⟩

def LinkRequest.closed (r : LinkRequest) := r.executable == some true && r.optimize

abbrev LinkRequest.planLinked (r : LinkRequest) (program : Checked) (units : List Unit) : Result LinkPlan :=
  let options := r.options units
  plan program r.exports r.trusted options.summaries options.optimize (.ofList r.objectCalls)
    (.ofList r.archiveWorkers) options.debugDirs? r.closed r.selection options.separate

/-- Plan over the decoded units in the driver's package order. -/
def LinkRequest.compile (r : LinkRequest) (units : List Unit) : Result LinkPlan := do
  let program ← link units
  r.planLinked program units

/-- Disposing a record is an implicit call. Make it an ordinary private
    link root before selecting workers and grants. -/
def LinkRequest.explicitRoots (r : LinkRequest) (program : Checked) : Result LinkRequest := do
  if r.exports.any (fun e => e.symbol.startsWith StorageProvider.cleanupPrefix) then
    throw "reserved cleanup entry name"
  let cleanup ← cleanupRoots program (rootsFor r.selection r.exports)
  if cleanup.isEmpty then return r
  let selection := r.selection.map fun s => {s with roots := s.roots ++ cleanup.map (·.name)}
  return {r with exports := r.exports ++ cleanup,selection}

def LinkRequest.compileSources (request : LinkRequest) (units : List Unit) : Result LinkPlan := do
  let program ← link units
  let r ← request.explicitRoots program
  r.planLinked program units

end Vive.Compiler.Package
