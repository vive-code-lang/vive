-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Recipes
import Vive.Core.Native

/-! Render a planned native object or host wrapper. -/
namespace Vive.Compiler.Package
open Core Lean

/-- Name the providers actually compiled in this unit. A linked call
    stops here, even if its worker has further foreign dependencies. -/
def providerOrigins (bodies : List Body) (storage : List String := []) : List String := Id.run do
  let mut found := Std.HashSet.ofList storage
  for b in bodies do
    if b.decl.nativeLeaf matches some (.external _) then
      found := found.insert b.decl.origin
  return found.toList.mergeSort

/-- The final build names headers by the granted declaration's origin. -/
abbrev ProviderHeaders := Std.HashMap String String

private def includes (headers : ProviderHeaders) (layout : Native.Layout) (bodies : List Body) : List String := Id.run do
  if headers.isEmpty then return []
  let names := Std.HashSet.ofList ((providerOrigins bodies layout.storageOrigins).filterMap fun origin => headers[origin]?)
  return names.toList.mergeSort.map fun path => "#include \"" ++ path ++ "\""

private def publicWorker (l : Native.Lowering) (n symbol : String) : Result String := do
  let q ← l.graph.procedure n
  let args := q.decl.args.zipIdx
  let formal := "struct vive_row *const *banks" :: args.map fun (_,i) => s!"void *a{i}"
  let actuals := args.map fun (s,i) =>
    (if (l.inputs.getD n []).contains i then "*" else "") ++ "((" ++ l.layout.ctype s.ty ++ s!" *)a{i})"
  let actuals := (if l.frames.banked n then ["banks"] else []) ++ actuals
  let signature := "int " ++ symbol ++ "(" ++ String.intercalate ", " formal ++ ")"
  return "struct vive_row;\n" ++ Native.HostABI.specialize signature ++ " {\n  return " ++
    l.toModule.symbol n ++ "(" ++ String.intercalate ", " actuals ++ ");\n}"

structure AccessRemark where
  procedure : String
  pc : Nat
  location : String
  width : Nat
  proved : Bool
  deriving ToJson

structure InlineHost where
  symbol : String
  fpEnvironment : Bool
  wrapper : Native.HostABI.Wrapper
  unit : C.TranslationUnit
  typeExtents : List Native.TypeExtent
  imports? : Option Native.HeaderImports := none

/-- The package owns the worker symbols and each resident type's disposer.
    All translation units use these same addresses, including on faults. -/
private def importTable (layout : Native.Layout) (b : Native.HeaderImports) :=
  let declarations := b.workers.map fun (name,n) => s!"extern int {name}({Native.workerParams n});"
  let drops := b.stores.map layout.dropName
  b.declaration layout ++ String.intercalate "\n" declarations ++ "\nconst struct " ++ b.symbol ++ " " ++
    b.symbol ++ " = { " ++ String.intercalate ", " (drops ++ b.workers.map Prod.fst) ++ " };"

/-- Redirect direct calls only. Taking the address still names the external ABI. -/
private def InlineHost.preamble (h : InlineHost) :=
  Native.exportHeader h.fpEnvironment ++ "\n" ++
    s!"#define {h.symbol}(...) VIVE_INLINE_FN({h.symbol})(__VA_ARGS__)\n"

def InlineHost.extentsAt (h : InlineHost) (start : Nat) :=
  let offset := start + h.preamble.utf8ByteSize
  h.typeExtents.map (·.shift offset)

def InlineHost.definition (h : InlineHost) :=
  h.preamble ++ h.unit.render ++ s!"VV_HEADER_ENTRY(::, {h.symbol})\n" ++ h.wrapper.inlineBorrowed

/-- Retain both definitions when the public header exposes an inline body. -/
structure NativeProduct where
  unit : C.TranslationUnit
  host? : Option Native.HostABI.Wrapper
  inline? : Option InlineHost
  remarks : Array AccessRemark

def NativeProduct.code (p : NativeProduct) := p.unit.render

def NativeProduct.header (p : NativeProduct) := p.host?.map fun entry =>
  match p.inline? with
  | none => entry.publicHeader
  | some h => entry.publicHeader ++ h.definition

/-- Files written by the package driver for a single unit or a group
of retained-state units. -/
structure NativeFiles where
  code : String
  header : Option String
  remarks : Array AccessRemark
  prototypes : List Native.HostABI.Prototype
  typeExtents : List Native.TypeExtent

def NativeProduct.prototype? (p : NativeProduct) := p.host?.bind (·.prototype?)

def NativeProduct.files (p : NativeProduct) : NativeFiles :=
  let extents := p.host?.toList.flatMap fun entry =>
    entry.typeExtents ++ p.inline?.toList.flatMap (·.extentsAt entry.publicHeader.utf8ByteSize)
  ⟨p.code,p.header,p.remarks,p.prototype?.toList,extents⟩

def Recipe.tables (recipe : Recipe) (graph : Checked) : PreparedTables :=
  .forWorkers <| Thunk.mk fun _ =>
    match recipe.initializers? with
    | none => graph
    | some init =>
      let sigs := SSA.signatures (init.bodies.map (·.decl))
      {records := init.records, procs := init.bodies.map (·.open sigs)}

/-- The linker assigns each computed array to one translation unit that
    already contains its initializer. A sole reader can keep it private. -/
abbrev RowOwners := Std.HashMap String (String × Bool)

def Recipe.prepare (recipe : Recipe) (names := "vv_") (owners : RowOwners := {}) (coEntries : List String := []) : Result (Checked × Native.Lowering) := do
  let sigs := SSA.signatures (recipe.bodies.map (·.decl))
  let graph := ByteLiterals.intern {
    records := recipe.records, procs := recipe.bodies.map (·.open sigs),
    coEntries, residentEdits := if recipe.inlineBodies.isEmpty then recipe.residents else []}
  let root := recipe.root
  let effects := Std.HashMap.ofList recipe.effects
  let options : Optimizer.Options := if recipe.optimize then {} else
    {contexts := false, variants := false, differenceBounds := false, loopLowering := false, accesses := false}
  let options := recipe.debugDirs?.elim options fun sourceDirs =>
    options.withDebug {sourceDirs, stepping := !recipe.optimize}
  let boundary := if recipe.host then Native.CallBoundary.host else .worker (recipe.flags.testBit 1)
  let images := Std.HashMap.ofList <| recipe.rowImages.filterMap fun (name,image) =>
    owners[image.symbol name]?.map fun (_,internal) => (name, {image with internal})
  let l ← Native.Lowering.prepare graph root names (!recipe.freshBanks) (freshBanks := recipe.freshBanks)
    (boundary := boundary) (separate := true) (options := options)
    (imported := fun n k => (effects[n]?).getD (CallSummary.unknown k))
    (rowImage? := fun name => images[name]?)
  return (graph,l)

/-- Keep a table provider reachable but stop before its initializer.
    Recipes retain the full checked graph for evaluation and edits. -/
def Recipe.runtimeMembers (r : Recipe) (done : String → Bool) (edges : String → List String) (coEntries : List String := []) :
    Result (Std.HashSet String) := do
  let live ← Analysis.Reachable.foldFromRoots (r.root :: coEntries) id
    (fun n => .ok (if done n then [] else edges n)) (fun _ _ => ()) ()
  return live.members

private def Recipe.emitted (r : Recipe) (l : Native.Lowering) : Result Native.Lowering := do
  let done := fun n => (l.rowImage? n).any (·.complete)
  if !r.rowImages.any (fun row => done row.1) then return l
  let procs := l.graph.procs.toArray
  let edges := dependencies (.ofList l.graph.residentEdits)
  let live ← r.runtimeMembers done (fun n => edges procs[l.procedureIds[n]!]!) l.graph.coEntries
  return {l with workerFrames := l.workerFrames.filter (live.contains ·.proc.decl.name)}

/-- Native emission choices within an already planned object. -/
structure RenderPolicy where
  protect : Std.HashSet String := {}
  inlineWorkers : Std.HashMap String (Std.HashSet String) := {}
  frames : Native.BoundWorker.Frames := {}
  rows : RowOwners := {}
  sourceMembers : Std.HashSet String := {}
  masked : Std.HashSet String := {}

/-- The host supplies raw words. Check the same interval and active constructor
    that an admitted Core caller must establish statically. -/
def WordContract.invalidInput (r : WordContract) : String :=
  let word := s!"x{r.slot}"
  let low := s!"{word} < UINT64_C({r.low})"
  let high := s!"{word} > UINT64_C({r.high})"
  let test := if r.low == 0 then high else if r.high == StoredWord.wordMax then low
              else "(" ++ low ++ (if r.wraps then " && " else " || ") ++ high ++ ")"
  String.intercalate " && " (r.guards.map (fun (i,tag) => s!"x{i} == UINT64_C({tag})") ++ [test])

def Recipe.inlineHost? (recipe : Recipe) (headers : ProviderHeaders) (policy : RenderPolicy) :
    Result (Option InlineHost) := do
  if recipe.inlineBodies.isEmpty || policy.masked.contains recipe.symbol then return none
  let root := recipe.root
  let symbol := recipe.symbol
  let localRecipe := {recipe with bodies := recipe.inlineBodies, inlineBodies := [], effects := []}
  let (graph,l) ← localRecipe.prepare (embeddedPrefix symbol) policy.rows
  let q ← graph.procedure root
  let stores := recipe.stateTypes
  -- The header needs all the ordinary types, but only descriptors for stores.
  let workers := l.graph.procs.flatMap fun p => match p.decl.nativeLeaf with
    | some (.linked w) =>
      let provide := fun strict => ((Native.workerLink w.toLinkedWorker strict).symbol,p.decl.args.length)
      let ordinary := provide (l.protectsWorker p.decl.name)
      if l.controls.any (·.shared.contains p.decl.name) then [ordinary,provide true] else [ordinary]
    | _ => []
  -- An uncalled method can expose a store layout without using its disposer.
  let layout ← if stores.isEmpty && workers.isEmpty && !l.layout.types.any Foreign.isStore then pure l.layout else do
    let params := graph.procs.flatMap fun p => p.decl.slots.map (·.ty)
    -- Only entry parameters and method transfers name visible buffer elements.
    let declared := graph.records.flatMap fun r => r.vtable.flatMap fun (_, slots) =>
      slots.filterMap Foreign.transferStore?
    let elements := (storeTypes q.decl ++ declared).eraseDups.filterMap fun
      | .buf elem => if ObjectShape.plainElement graph.records elem then some elem else none
      | _ => none
    let types ← Native.headerTypes graph (params ++ elements)
    pure {Native.Layout.fromTypes graph types false with
                       namePrefix := l.layout.namePrefix, separate := true,
                       imports? := some ⟨"vv_link_" ++ symbol, stores, workers⟩}
  let layout ← layout.withMembers graph policy.sourceMembers
  let l := {l with layout}
  let wrapper ← Native.HostABI.exportWrapper l.toModule q symbol false true false
    (invalidInputs := recipe.entryRanges.map WordContract.invalidInput)
  let (unit,extents) ← (← localRecipe.emitted l).renderWithTypes (tables := localRecipe.tables graph) (wrappers := [wrapper.code]) (boundary := wrapper.snapshots ++ stores)
    (providerIncludes := includes headers layout recipe.inlineBodies)
    (inlineWorkers := policy.inlineWorkers.getD symbol {})
    (tableReads := {image? := l.rowImage?})
  let providers ← Native.checkForeignSymbols l symbol
  let foreigns := if providers.isEmpty then [] else [Native.providerDeclarations providers]
  let declarations := unit.declarations ++ foreigns
  return some ⟨symbol,l.fpEnvironment,wrapper,{unit with declarations},extents,layout.linkedImports?⟩

/-- Constructors and projections publish a package disposer. Their bound wrapper must
    run in the group that owns that address, even when the body is separate. -/
def Recipe.splitFrames (r : Recipe) : List BoundEntry := Id.run do
  if r.boundEntries.isEmpty then return []
  let some body := r.bodies.find? (·.decl.name == r.root) | return []
  let entry := body.decl
  let owners := Native.HostABI.Snapshot.ownerTypes r.records entry
  if entry.args.any (fun s => !s.live && owners.contains s.ty.referent) then return []
  return r.boundEntries

/-- A sole local host with fresh loans can share its split execution body.
    Constructors retain the host's disposer identity. -/
def Recipe.sharedFrame (r : Recipe) : Bool :=
  match r.splitFrames with
  | [frame] => frame.exclusive
  | _ => false

def Recipe.reborrow (r : Recipe) :=
  if r.sharedFrame then r.boundCall.getD [] else []

def Recipe.companions (recipe : Recipe) : List (Native.HostABI.Form × List Nat) :=
  let side := if recipe.splitFrames.isEmpty then Native.HostABI.BoundPart.whole else .dispatch
  (if recipe.callSite then [(.site, recipe.reborrow)] else []) ++ recipe.boundCall.toList.map (.bound side, ·)

/-- Export the same frame through the ordinary and, when needed, protected symbol. -/
private def workerExports (recipe : Recipe) (l : Native.Lowering) (guarded := false) : Result (List String) := do
  let symbol := if guarded then Native.protectedSymbol recipe.symbol else recipe.symbol
  let workers ← if recipe.sharedFrame then pure [] else do
    pure [← publicWorker l recipe.root symbol]
  let some w := recipe.directEntry? | return workers
  let root := recipe.root
  let q ← l.graph.procedure root
  let link := Native.directWorker (Native.workerLink w guarded) l.layout q.decl.args (l.inputs.getD root []) false
  let call := l.toModule.symbol root ++ "(" ++ String.intercalate ", " link.operands ++ ")"
  return workers ++ [Native.HostABI.specialize link.prototype ++ " {\n  return " ++ call ++ ";\n}"]

/-- A group of entries sharing a state disposer also shares its C declaration
    scope. Both sides of a bound entry use the same public frame layout. -/
structure UnitDeclarations where
  frames : Std.HashSet String := {}
  widths : List WordWidth := []
  lanes : List (IR.LaneOp × IR.LaneWidth) := []

def UnitDeclarations.add (s : UnitDeclarations) (recipe : Recipe) (l : Native.Lowering) : UnitDeclarations where
  frames := recipe.splitFrames.foldl (fun seen frame => seen.insert frame.symbol) s.frames
  widths := (s.widths ++ l.widths).eraseDups
  lanes := (s.lanes ++ l.lanes).eraseDups

def UnitDeclarations.wordHelpers (s : UnitDeclarations) (l : Native.Lowering) :=
  let widths := l.widths.filter (!s.widths.contains ·)
  let lanes := l.lanes.filter (!s.lanes.contains ·)
  ({l with widths,lanes} : Native.Lowering).wordHelpers

/-- A linked worker can also be called under controls admitted by its caller. -/
private def Recipe.workerContexts (recipe : Recipe) (l : Native.Lowering) (protect : Bool) :
    Result Native.Lowering := do
  if !protect || l.entryFP then return l
  let controls ← Native.WorkerControls.plan l.graph recipe.root false true l.effectfulDrops
  let m := {l.toModule with controls := some controls}
  return {l with toModule := m, protectedNames := m.controlSymbols}

def renderUnit (recipe : Recipe) (graph : Checked) (l : Native.Lowering)
    (types : String) (headers : ProviderHeaders) (options : RenderPolicy := {}) (seen : UnitDeclarations := {})
    (others : List Recipe := []) : Result NativeProduct := do
  let inlineWorkers := options.inlineWorkers.getD recipe.symbol {}
  let protect := options.protect.contains recipe.symbol
  let root := recipe.root
  let symbol := recipe.symbol
  let routed ← recipe.workerContexts l protect
  let mut decls := [Native.exportHeader l.fpEnvironment]
  let cleanup := recipe.host && symbol.startsWith StorageProvider.cleanupPrefix
  let cleanupFP := cleanup && (l.entryFP || (recipe.flags.testBit 4 && !symbol.startsWith StorageProvider.effectPrefix))
  if protect || cleanupFP then decls := decls ++ ["#include \"ieee_control.h\""]
  if l.frames.runtime || recipe.runtime then decls := "#include \"vive_frame.h\"" :: decls
  let concurrent := Native.Mask.required graph
  if concurrent || !options.masked.isEmpty then decls := "#include <pthread.h>" :: decls
  let providers ← Native.checkForeignSymbols l symbol
  let prototypes := providers.map fun (name,shape) => Native.foreignPrototype name shape
  let (wrappers, host, embedded) ← if recipe.host then do
    let q ← graph.procedure root
    let q := if cleanup then {q with decl := {q.decl with isPrivate := false}} else q
    let invalid := recipe.entryRanges.map WordContract.invalidInput
    let declared := seen.frames.contains symbol
    let masked := concurrent || options.masked.contains symbol
    let wrapper ← Native.HostABI.exportWrapper l.toModule q symbol masked false false
      (cleanupFP := cleanupFP) (invalidInputs := invalid) (reborrow := recipe.reborrow) (sharedFrame := recipe.sharedFrame) (storageDeclared := declared)
    let extra ← recipe.companions.mapM fun (form, reborrow) =>
      Native.HostABI.companion form l.toModule q symbol masked invalid reborrow recipe.sharedFrame declared
    let typedHeader := if extra.isEmpty then wrapper.typedHeader
      else some (String.intercalate "\n" (wrapper.publicHeader :: extra.map Prod.snd))
    let embedded ← recipe.inlineHost? headers options
    pure (wrapper.code :: extra.map Prod.fst, if cleanup then none else some {wrapper with typedHeader}, embedded)
  else do
    let output ← (recipe :: others).mapM fun recipe => do
      let root := recipe.root
      let workers ← workerExports recipe l
      let extra ← if protect then
          workerExports recipe {l with localSymbols := routed.protectedNames} true
        else pure []
      let frames ← recipe.splitFrames.mapM fun frame => do
        let q ← graph.procedure root
        let masked := concurrent || options.masked.contains recipe.symbol
        let w ← Native.HostABI.exportWrapper l.toModule q frame.symbol masked false false
          (form := .bound .execute) (reborrow := frame.reborrow) (storageDeclared := seen.frames.contains frame.symbol)
        return w.code
      return workers ++ extra ++ frames
    pure (output.flatten, none, none)
  let tableReads := Std.HashMap.ofList recipe.literalReads
  let definitions ← (if recipe.host then pure [] else
    if tableReads.contains root then (graph.procedure root).map fun q =>
      (literalWorker? q).toList.map (Native.tableDefinition root)
    else pure [])
  let tables := recipe.tables graph
  let owns := (graph.entryIndex symbol).contains
  let mut definitions := definitions
  for (name,image) in recipe.rowImages do
    if let some (owner,internal) := options.rows[image.symbol name]? then
      if owns owner then
        let proc := (← graph.procedure name).decl
        definitions := (← ({image with internal}).definition l.toModule proc (tables.words graph)) :: definitions
  let direct := Std.HashSet.ofList recipe.directCalls
  -- A linked host needs no raw worker bridge when every path calls vv_exec.
  let bodies ← if recipe.host && recipe.sharedFrame then pure {l with workerFrames := []} else recipe.emitted routed
  let policy : Native.InlinePolicy := if recipe.host then .host else .clones
  let defs ← bodies.definitions (some ⟨root, policy⟩) tables (wrappers := wrappers)
    (direct := direct.contains) (inlineWorkers := inlineWorkers)
    (tableReads := {literal? := fun n => tableReads[n]?, image? := l.rowImage?})
    (providers := (recipe :: others).filterMap (·.directEntry?)) (frames := options.frames)
  let mut remarks := #[]
  for worker in l.workerFrames do
    for h : pc in [:worker.proc.code.size] do
      if let some a := Optimizer.Access.atInstr worker.proc.code[pc] then
        remarks := remarks.push ⟨worker.proc.decl.name,pc,worker.proc.decl.body[pc]!.location,a.width,worker.toProcedure.inBounds pc⟩
  let bindings := (embedded.bind (·.imports?)).toList.map (importTable l.layout)
  let code : C.TranslationUnit := ⟨decls ++ [types] ++ seen.wordHelpers l ++ prototypes, bindings ++ definitions ++ defs⟩
  return ⟨code, host, embedded, remarks⟩

/-- Finish the unit's layout before building any wrapper. A temporary
    owned only by the inline body also needs a disposer in this unit. -/
def Recipe.prepareUnit (recipe : Recipe) (policy : RenderPolicy) (coEntries : List String := []) : Result (Checked × Native.Lowering) := do
  let (graph,l) ← recipe.prepare (owners := policy.rows) (coEntries := coEntries)
  let layout ← if recipe.inlineBodies.isEmpty || recipe.stateTypes.all l.layout.types.contains then
    pure l.layout
  else do
    let layout ← Native.Layout.make l.graph (l.layout.types ++ recipe.stateTypes)
    pure {layout with separate := true, runStores := l.layout.runStores}
  let layout ← layout.withMembers graph policy.sourceMembers
  return (graph, {l with layout})

def render (recipe : Recipe) (headers : ProviderHeaders := {}) (options : RenderPolicy := {}) : Result NativeProduct := do
  let (graph,l) ← recipe.prepareUnit options
  let types ← l.layout.emit l.graph (providerIncludes := includes headers l.layout recipe.bodies)
  renderUnit recipe graph l types headers options

/-- All entries are open optimizer roots and receive their original worker ABI. -/
def renderWorkers (recipe : Recipe) (others : List Recipe) (headers : ProviderHeaders)
    (options : RenderPolicy) : Result NativeFiles := do
  let (graph,l) ← recipe.prepareUnit options (others.map (·.root))
  let types ← l.layout.emit l.graph (providerIncludes := includes headers l.layout recipe.bodies)
  return (← renderUnit recipe graph l types headers options {} others).files

/-- Within one checked link, the local drop function identifies a retained
    store. Share its layout and definition, keeping each entry's admission,
    calling convention and effects independent. -/
def stateProducts (entries : List Recipe) (headers : ProviderHeaders) (options : RenderPolicy := {}) :
    Result (List NativeProduct) := do
  let mut records : Std.HashMap String Record := {}
  let mut types := []
  for entry in entries do
    types := entry.bodies.flatMap (fun b => b.decl.slots.map (·.ty)) ++ entry.stateTypes ++ types
    for r in entry.records do records := records.insert r.name r
  let graph : Checked := {records := records.toList.map Prod.snd, procs := []}
  let layout ← Native.Layout.make graph types
  let layout ← layout.withMembers graph options.sourceMembers
  let layout := {layout with separate := true}
  let decls ← layout.emit graph (providerIncludes := includes headers layout (entries.flatMap (·.bodies)))
  -- Release each decoded entry once its declaration scope and product are known.
  let (products,_) ← entries.zipIdx.foldlM (init := (#[], ({} : UnitDeclarations))) fun (products,seen) (entry,i) => do
    let (g,l) ← entry.prepare (owners := options.rows)
    -- Different entries can import the same worker into one translation unit.
    let m := l.toModule
    let names := l.graph.procs.toArray.map fun q => m.symbol q.decl.name ++ "_" ++ toString i
    let m := {m with layout, localSymbols := names}
    let product ← renderUnit entry g {l with toModule := m, protectedNames := m.controlSymbols} (if i == 0 then decls else "") headers options seen
    return (products.push product, seen.add entry l)
  return products.toList

/-- Keep all declarations together even when the driver publishes each
    inline definition in a different source's header. -/
def renderStateWithSplits (entries : List Recipe) (headers : ProviderHeaders := {}) (options : RenderPolicy := {}) :
    Result (NativeFiles × List (String × Nat)) := do
  let products ← stateProducts entries headers options
  let mut header := ""
  let mut extents := #[]
  for wrapper in products.filterMap (·.host?) do
    unless header.isEmpty do header := header ++ "\n"
    let offset := header.utf8ByteSize
    for e in wrapper.typeExtents do
      extents := extents.push (e.shift offset)
    header := header ++ wrapper.publicHeader
  let mut splits := []
  for p in products do
    if let some h := p.inline? then
      splits := (h.symbol,header.utf8ByteSize) :: splits
      extents := extents ++ (h.extentsAt (header.utf8ByteSize + 1)).toArray
      header := header ++ "\n" ++ h.definition
  let prototypes := products.filterMap (·.prototype?)
  return (⟨String.join (products.map (·.code)), some header, #[], prototypes, extents.toList⟩,splits.reverse)

def renderState (entries : List Recipe) : Result NativeFiles :=
  (renderStateWithSplits entries).map Prod.fst

end Vive.Compiler.Package
