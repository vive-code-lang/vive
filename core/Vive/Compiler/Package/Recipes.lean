-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Placement

/-! Build each selected worker or host recipe, retaining the bodies
    and boundary facts read while planning that unit. -/
namespace Vive.Compiler.Package
open Core Lean

/-- A native object owns its entry and local callees. Calls to other objects
    use their declared worker ABI. -/
structure Recipe where
  symbol : String
  roots : List (String × String)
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
  inlineBodies : List Body := []
  stateTypes : List Ty := []
  deriving ToJson, FromJson

structure UnitReads where
  bodies : List String
  boundaries : List String
  prices : List String := []
  deriving ToJson

structure LinkPlan where
  units : List Recipe
  reads : List String
  nodes : List (String × Node)
  facts : List (String × Boundary)
  uses : List (String × UnitReads)
  specialized : Bool
  bankRoots : List String
  deriving ToJson

private def requiredRecords (records : List Record) (types : List Ty) :=
  let required := Std.HashSet.ofList ((types.filterMap fun | .named n _ => some n | _ => none) ++
    (HostView.schema records types).map (·.name))
  records.filter (required.contains ·.name)

def recordsFor (program : Checked) (roots : List Ty) : Result (List Record) := do
  return requiredRecords program.records (← Native.reachableTypes program roots)

abbrev Placement.unitRecords (layout : Placement) := recordsFor layout.workers.graph

private def recordsIndexed (layout : Placement) (roots : List Ty) : Result (List Record) := do
  let types := (← Analysis.Postorder.ofRoots roots (fun t => (layout.types.read t).1)).1
  return requiredRecords layout.workers.graph.records types

@[csimp] private theorem recordsAt_eq : Placement.unitRecords = recordsIndexed := by
  funext l roots
  have same := funext (fun t => (l.types.read t).property)
  unfold Placement.unitRecords recordsFor Native.reachableTypes recordsIndexed
  rw [same]
  simp only [bind_assoc, pure_bind]

structure RecipeOptions where
  summaries : Std.HashMap String CallSummary
  optimize : Bool
  debugDirs? : Option (List (String × String))
  separate : Std.HashSet String := {}

/-- A worker boundary applies within a file too. File boundaries alone
    still allow imports between members of that file. -/
def RecipeOptions.external (o : RecipeOptions) (origin : String) (callee : CheckedProc) :=
  !o.separate.isEmpty && (o.separate.contains callee.decl.name ||
    (callee.decl.origin != origin && o.separate.contains callee.decl.origin))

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

def Placement.part (layout : Placement) (options : RecipeOptions) (copies : Std.HashSet String)
    (member n : String) : Part :=
  let q := layout.workers.byName[n]!
  let shared := n != member && layout.boundaries.contains n
  let external := options.external layout.workers.byName[member]!.decl.origin
  if shared && (!copies.contains n || external q) then
    let fact := layout.facts.read n
    -- A byte-view leaf can become profitable to inline without changing its ABI.
    let watch := (options.inlineCalls && q.decl.args.any (·.ty.isByteView)) ||
      (options.optimize && layout.localImports member && q.decl.cold)
    ⟨n,fact.body,[],some fact.effects,.signature watch⟩
  else
    -- Keep a distinct definition for Clang to record the inline call chain.
    let table? := if layout.convention.hostOnly then literalWorker? else fun _ => none
    let (body,imports) := if options.inlineCalls then Optimizer.ImportBody.atCalls layout.importSources q external table? else (q,[])
    let effects := match body.decl.nativeLeaf with
      | some (.linked w) => some ((options.summaries[w.symbol]?).getD (CallSummary.unknown q.decl.args.length))
      | _ => none
    ⟨n,Body.pack body,layout.dependencies body,effects,.definition shared imports⟩

structure UnitContent where
  bodies : Array Body := #[]
  effects : List (String × CallSummary) := []
  imports : List String := []
  reads : Std.HashSet String := {}
  contacts : Std.HashSet String := {}

def UnitContent.add (out : UnitContent) (part : Part) : UnitContent :=
  let n := part.name
  let bodies := out.bodies.push part.body
  let effects := match part.effects with
    | some summary => (n,summary) :: out.effects
    | none => out.effects
  match part.access with
  | .signature watch =>
    {out with bodies, effects, contacts := out.contacts.insert n,
              reads := if watch then out.reads.insert n else out.reads}
  | .definition copied imports =>
    {out with bodies, effects, reads := (out.reads.insert n).insertMany imports,
              imports := imports ++ (if copied then n :: out.imports else out.imports)}

def Placement.copies (layout : Placement) (optimize : Bool) (member : String) : Std.HashSet String × ImportReads :=
  if optimize && layout.localImports member then (layout.localCopies.get, {})
  else if optimize then
    (loopBodies layout.workers.byName layout.dependencies (layout.prices.getD · none)
      (fun n => (layout.facts.read n).scalarExpression) layout.boundaries member).run {}
  else ({}, {})

def Placement.gather (layout : Placement) (options : RecipeOptions) (copies : Std.HashSet String)
    (reads : ImportReads) (member : String) :=
  Analysis.Reachable.foldFromRoots [member] (layout.part options copies member)
    (fun part => .ok part.targets) UnitContent.add {reads := reads.bodies}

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

def buildWorker (layout : Placement) (options : RecipeOptions) (member : String) : Result (Recipe × UnitReads) := do
  let (copies,examined) := layout.copies options.optimize member
  let collected ← layout.gather options copies examined member
  let content := collected.value
  let bodies := content.bodies.toList
  let records ← layout.unitRecords (bodies.flatMap fun q => q.decl.slots.map (·.ty))
  let residents := layout.workers.graph.residentEdits.filter (collected.members.contains ·.1)
  let prices := examined.prices.toList.filter (!content.reads.contains ·)
  let contacts := content.contacts.toList
  let direct := if options.optimize then layout.sourceLinks options.separate member contacts else (none,[])
  let recipe := {
    symbol := member, roots := [(member,member)], host := false, freshBanks := layout.convention.fresh member
    flags := layout.convention.flags.getD member 0
    stateTypes := (bodies.flatMap (fun q => Foreign.hostOwners records q.decl)).eraseDups
    boundEntries := layout.framesFor member
    directEntry? := direct.1
    directCalls := direct.2
    literalReads := layout.literalReads options contacts (some member)
    optimize := options.optimize, debugDirs? := options.debugDirs?, runtime := layout.convention.runtime member
    bodies, records, residents, effects := content.effects, imports := content.imports.eraseDups : Recipe}
  return (recipe,⟨content.reads.toList,contacts,prices⟩)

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
  -- A sole host of a plain value leaf owns its definition. Sliced replans
  -- retain the global boundaries, even when other callers are out of view.
  let direct := !layout.boundaries.contains root
  let wrapper := if direct then Body.pack q else (layout.facts.read root).body
  let inlineBodies ← layout.inlineBodies entry
  let names := inlineBodies.map (·.decl.name)
  let types := (wrapper :: inlineBodies).flatMap fun b => b.decl.slots.map (·.ty)
  let records ← layout.unitRecords types
  let recipe := {
    symbol := entry.symbol, roots := [(root,entry.symbol)], host := true, freshBanks := true
    flags := layout.convention.flags.getD root 0
    callSite := entry.callSite, boundCall := entry.boundCall
    boundEntries := if direct || (layout.framesFor root).isEmpty then [] else entry.boundEntry?.toList
    optimize := options.optimize, debugDirs? := options.debugDirs?, entryRanges := entry.entryRanges
    runtime := layout.convention.runtime root || q.decl.args.head?.any (·.ty == .owner)
    stateTypes := headerStores records wrapper.decl inlineBodies
    bodies := [wrapper], records, inlineBodies
    literalReads := if direct then [] else layout.literalReads options [root]
    effects := if wrapper.decl.nativeLeaf.isSome then [(root,(layout.facts.read root).effects)] else []
    residents := headerResidents layout.workers.graph.residentEdits names, imports := [] : Recipe}
  let reads := if entry.headerInline then names else if direct then [root] else []
  return (recipe,⟨reads,(if direct then [] else [root]) ++ headerLinks inlineBodies,[]⟩)

/-- Always respect the global boundary set when replanning a slice. -/
def Placement.hostDefinition (l : Placement) (entry : Export) : Bool :=
  let root := l.workers.exportRoot entry
  !entry.headerInline && !l.boundaries.contains root && l.workers.byName[root]!.decl.nativeLeaf.isNone

def buildHost (layout : Placement) (options : RecipeOptions) (entry : Export) : Result (Recipe × UnitReads) := do
  unless layout.hostDefinition entry do return ← buildWrapper layout options entry
  let root := layout.workers.exportRoot entry
  let q := layout.workers.byName[root]!
  let (worker,uses) ← buildWorker layout options root
  return ({worker with
    symbol := entry.symbol, roots := [(root,entry.symbol)], host := true, freshBanks := true
    callSite := entry.callSite, boundCall := entry.boundCall, boundEntries := []
    entryRanges := entry.entryRanges, stateTypes := (hostStateTypes worker.records q.decl ++ worker.stateTypes).eraseDups
    runtime := layout.convention.runtime root || q.decl.args.head?.any (·.ty == .owner)},uses)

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
  let outputs ← Units.emit {} layout.entries (buildWorker layout options)
  let outputs ← outputs.emit (layout.hosts exports) (buildHost layout options)
  return {
    units := outputs.recipes, reads := layout.workers.reads, nodes := layout.nodes, uses := outputs.uses
    facts := layout.entries.map fun n => (n, layout.facts.read n)
    specialized := !layout.workers.named.isEmpty, bankRoots := layout.convention.bankRoots}

def plan (program : Checked) (exports : List Export) (trusted : List String)
    (summaries : Std.HashMap String CallSummary := {}) (optimize := true)
    (objects : Std.HashMap String (List String) := {}) (archiveWorkers : Std.HashSet String := {})
    (debugDirs? : Option (List (String × String)) := none) (closed := false)
    (selection : Option Selection := none) (separate : Std.HashSet String := {}) : Result LinkPlan := do
  let layout ← Placement.prepare program exports trusted summaries objects archiveWorkers closed selection
  layout.link exports ⟨summaries,optimize,debugDirs?,separate⟩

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

/-- Plan over the decoded units in the driver's package order. -/
def LinkRequest.compile (r : LinkRequest) (units : List Unit) : Result LinkPlan := do
  let program ← link units
  let options := r.options units
  plan program r.exports r.trusted options.summaries options.optimize (.ofList r.objectCalls)
    (.ofList r.archiveWorkers) options.debugDirs? r.closed r.selection options.separate

end Vive.Compiler.Package
