-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Compiler.Package.Admission
import Vive.Compiler.Package.Refinements
import Vive.Core.Native
import Vive.Core.Optimize.ImportBody
import Vive.Compiler.Package.LoopBodies
import Vive.Compiler.Package.Objects

namespace Vive.Compiler.Package
open Core Lean

structure Export where
  name : String
  symbol : String
  host : Bool := true
  entryRanges : List WordContract := []
  headerInline : Bool := false
  deriving ToJson, FromJson

/-- A native object owns its entry and local callees. Calls to other objects
    use their declared worker ABI. -/
structure Recipe where
  symbol : String
  roots : List (String × String)
  host : Bool
  freshBanks : Bool
  optimize : Bool
  debugDirs? : Option (List (String × String)) := none
  runtime : Bool
  bodies : List Body
  records : List Record
  residents : List (String × ResidentCall)
  effects : List (String × CallSummary)
  imports : List String
  entryRanges : List WordContract := []
  inlineBodies : List Body := []
  stateType : Option Ty := none
  deriving ToJson, FromJson

/-- Placement depends on the concrete graph, including shared helpers and
    symbols referenced by prebuilt objects. A slice keeps those boundaries. -/
structure Selection where
  roots : List String
  boundaries : List String
  selected : List String
  bankRoots : List String
  deriving FromJson

structure Node where
  source : Option String
  generatedTypes : List Ty
  providers : List String
  concrete : Bool
  privateWorker : Bool
  materialized : Bool
  scalarLeaf : Bool
  carriesBanks : Bool
  saves : Bool
  calls : List String
  price : Option Nat
  deriving ToJson

/-- What another object can observe across this boundary. The syntax-level
    refusal fact is also used when rechecking a composed byte access. -/
structure Boundary where
  body : Body
  effects : CallSummary
  flags : Nat
  neverRefuses : Bool
  deriving ToJson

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

/-- A saved stack can enter a shared worker through any caller. Follow
    calls both ways, stopping at callees that cannot use or pass on banks.
    Slices reuse this result until calls or either bank fact changes. -/
private def bankComponents (nodes : List (String × Node)) (external : Std.HashSet String) :
    Result (List String) := do
  let seeds := nodes.filterMap fun (n, node) =>
    if node.saves || (node.carriesBanks && external.contains n) then some n else none
  if seeds.isEmpty then return []
  let carrying := Std.HashSet.ofList (nodes.filterMap fun (n, node) =>
    if node.carriesBanks then some n else none)
  let edges := nodes.flatMap fun (n, node) => node.calls.flatMap fun callee =>
    if carrying.contains callee then [(n,callee), (callee,n)] else [(n,callee)]
  dependents edges seeds

private def opaqueBody (q : CheckedProc) (w : LinkedWorker) : CheckedProc :=
  let call := NativeLeaf.linked ⟨w, q.decl.linkageOrigin.isNone && q.decl.withoutRefusal q.code⟩
  let decl := {clientSignature (Admission.header q.decl) with nativeLeaf := some call}
  CheckedProc.ofCode decl #[] #[] #[] q.graph.calls

/-- Rebase concrete names on the defining symbol and concrete type arguments.
    File-local numbers assigned while lowering a different host root cannot
    affect worker identity or its calling convention. -/
private def rename (q : CheckedProc) (names : Std.HashMap String String)
    (sigs : SSA.Signatures) : CheckedProc :=
  let change := fun n => names.getD n n
  let decl := {q.decl with
    name := change q.decl.name
    callback := q.decl.callback.map fun (n,ts) => (change n,ts)
    byteMap := q.decl.byteMap.map fun m => {m with mapper := change m.mapper}}
  let code := q.code.map fun
    | .step (.call n ts args ws) yes no => .step (.call (change n) ts args ws) yes no
    | ins => ins
  {q with decl, graph := SSA.build decl code sigs}

private def recordsFor (program : Checked) (roots : List Ty) : Result (List Record) := do
  let types ← Native.reachableTypes program roots
  let required := Std.HashSet.ofList ((types.filterMap fun | .named n _ => some n | _ => none) ++
    (HostView.schema program.records types).map (·.name))
  return program.records.filter (required.contains ·.name)

/-- Local products and arrays use the worker's own typedefs. Their entire
    storage must be plain values, with no loans or resource obligations. -/
private def headerValue (records : List Record) (ty : Ty) : Bool :=
  (ty.collectParams fun
    | .array _ elem => some (.element elem)
    | .named name args => do
      let r ← records.find? (·.name == name)
      guard (!r.isResource && !r.isHostOwned && !r.isHostView && !r.isScoped &&
        r.vtable.isEmpty && r.cases.isEmpty && r.allocator.isNone)
      return .fields (r.fieldsAt args)
    | t => if t.isScalar then some (.done []) else none).isSome

def plan (program : Checked) (exports : List Export) (trusted : List String)
    (summaries : Std.HashMap String CallSummary := {}) (optimize := true)
    (objects : Std.HashMap String (List String) := {}) (archiveWorkers : Std.HashSet String := {})
    (debugDirs? : Option (List (String × String)) := none) (closed := false)
    (selection : Option Selection := none) : Result LinkPlan := do
  let roots := selection.elim (exports.map (·.name)) (·.roots)
  let (g,named) ← program.specializeRoots roots
  checkForeignOrigins g trusted
  checkNativeOrigins g trusted
  let links := Std.HashMap.ofList (named.map fun (i,n) => (n,i))
  let providers ← selectedProviders program named
  let originalBodies := program.proceduresByName
  let mut names := {}
  let mut instances : Std.HashMap String ProcInstance := {}
  let mut bindings : Std.HashMap String (List String) := {}
  let mut concrete : Std.HashMap String String := {}
  let mut workers := []
  let mut published := []
  for q in g.procs do
    if !named.isEmpty && !links.contains q.decl.name then continue
    let inst := links[q.decl.name]?.getD ⟨q.decl.name,[]⟩
    if let some original := originalBodies[inst.name]? then
      let selected := (providers.getD q.decl.name []).mergeSort
      let n := workerSymbol program.records original inst (if inst.types.isEmpty then [] else selected)
      names := names.insert q.decl.name n
      instances := instances.insert n inst
      unless selected.isEmpty do bindings := bindings.insert n selected
      if inst.types.isEmpty then concrete := concrete.insert inst.name n
      if q.decl.nativeLeaf.isNone then
        workers := n :: workers
        if archiveWorkers.contains inst.name then published := n :: published
  let change := fun (n : String) => names.getD n n
  let sigs := SSA.signatures <| g.procs.map fun q => {q.decl with name := change q.decl.name}
  let g := {g with
    procs := g.procs.map (rename · names sigs)
    residentEdits := g.residentEdits.map fun (n,e) => (change n,{e with target := change e.target})}
  let byName := g.proceduresByName
  let exportRoot := fun (entry : Export) => concrete[entry.name]!
  -- Specialization already took the union of the roots. Mixed host/archive
  -- requests need only one further traversal, over the host roots together.
  if exports.all (·.host) then Capabilities.checkCallable g
  else if exports.any (·.host) then
    let hosts := (exports.filter (·.host)).map fun e => ProcInstance.mk (exportRoot e) []
    let reachable ← g.instancesFrom hosts
    Capabilities.checkCallable {g with procs := reachable.map fun i => byName[i.name]!}
  let input := InputPlan.analyze g
  let effects := EffectPlan.build g input {
    lookup := fun n k => (summaries[n]?).getD (CallSummary.unknown k)
    isCallback := (HostView.ABI.direct none).isCallback }
  let faulty := (← g.callRestrictions [] .noFault).blocked
  let env := environment g
  let grants ← originGrants g
  let unsafeWorkers := (← g.callRestrictions [] .concurrent).blocked
  let isolation ← g.callRestrictions [] .isolated
  -- Host-only entries start with empty banks. Archives must accept saved
  -- words from callers. Keep the library's allocation observation policy.
  let hostOnly := closed || (exports.all (·.host) && archiveWorkers.isEmpty)
  let saves := fun (q : CheckedProc) =>
    (match q.decl.nativeLeaf with | some (.linked w) => w.banks | _ => false) ||
    (!closed && q.decl.slots.any (·.ty == .owner)) ||
    q.code.any fun ins => match ins with
      | .step op .. => BankEffects.needsBank q.decl.args.length false false op
      | _ => false
  let residents := Std.HashMap.ofList g.residentEdits
  let dependencies := fun (q : CheckedProc) => calls q ++ (residents[q.decl.name]?).toList.map (·.target)
  let plainValue := fun ty => (ObjectShape.ofType g.records ty).isOk
  let scalarLeaf := fun (q : CheckedProc) =>
    (dependencies q).isEmpty && q.decl.slots.all fun s => plainValue s.ty
  let nodes := g.procs.map fun q =>
    let n := q.decl.name
    let inst := instances[n]?
    (n, {source := inst.map (·.name), concrete := inst.any (·.types.isEmpty),
         generatedTypes := if inst.isSome then [] else q.decl.args.map (·.ty),
         providers := bindings.getD n [],
         privateWorker := q.decl.isPrivate, materialized := q.decl.nativeLeaf.isNone,
         scalarLeaf := scalarLeaf q,
         price := importPrice q,
         carriesBanks := (env.getD n 0).testBit 0,
         saves := hostOnly && saves q, calls := dependencies q : Node})
  let bankRoots ← match selection with
    | some s => pure s.bankRoots
    | none => if !hostOnly then pure [] else
        bankComponents nodes (nativeReferences byName (.ofList workers) objects)
  let observed := Std.HashSet.ofList bankRoots
  let fresh := fun n => hostOnly && !observed.contains n
  let banked := fun n => !fresh n && (env.getD n 0).testBit 0
  let runtime := fun n => banked n || (env.getD n 0).testBit 3
  let bankWrites ← BankEffects.byteBankWrites g byName banked
  let abi := fun n =>
    let flags := env.getD n 0
    let retained := input.getD n []
    (⟨n, retained, scalarPermissions g byName[n]! retained, faulty.contains n,
      banked n, bankWrites.getD n [], flags.testBit 1, flags.testBit 2,
      !unsafeWorkers.contains n, !isolation.blocked.contains n, none, grants.getD n []⟩ : LinkedWorker)
  let entries := match selection with
    | some s => s.boundaries.filter byName.contains
    | none =>
      let (leaves, others) := exports.partition fun e => e.host && scalarLeaf byName[exportRoot e]!
      objectRoots byName workers (published ++ others.map exportRoot) (leaves.map exportRoot)
        dependencies objects closed
  let boundaries := Std.HashSet.ofList entries
  let selected := selection.map fun s => Std.HashSet.ofList s.selected
  let wanted := fun n => selected.all (·.contains n)
  let entries := entries.filter wanted
  let boundary := fun n =>
    let q := byName[n]!
    let wrapper := if q.decl.nativeLeaf.isSome then q else opaqueBody q (abi n)
    ({body := Body.pack wrapper, effects := effects.published n n,
      flags := env.getD n 0, neverRefuses := q.decl.withoutRefusal q.code} : Boundary)
  let facts := Std.HashMap.ofList (g.procs.map fun q => (q.decl.name, Thunk.mk fun _ => boundary q.decl.name))
  let fact := fun n => (facts.getD n (Thunk.mk fun _ => boundary n)).get
  let mut recipes := []
  let mut uses := []
  let prices := Std.HashMap.ofList (nodes.map fun (n, node) => (n, node.price))
  for member in entries do
    let (copies, examined) := if optimize then
      (loopBodies byName dependencies (prices.getD · none) boundaries member).run {} else ({}, {})
    let mut reads := examined.bodies
    let mut contacts : Std.HashSet String := {}
    let mut seen := ({} : Std.HashSet String)
    let mut pending := [member]
    let mut body := #[]
    let mut used := []
    let mut facts := []
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let q := byName[n]!
      let shared := n != member && boundaries.contains n
      if shared && !copies.contains n then
        let worker := fact n
        body := body.push worker.body
        facts := (n,worker.effects) :: facts
        contacts := contacts.insert n
        -- A byte-view leaf that did not qualify today may become profitable
        -- without changing its public ABI or effects.
        if optimize && debugDirs?.isNone && q.decl.args.any (·.ty.isByteView) then
          reads := reads.insert n
      else
        reads := reads.insert n
        if shared then used := n :: used
        -- Keep a distinct definition for Clang to record the inline call chain.
        let (localBody,imported) := if optimize && debugDirs?.isNone then Optimizer.ImportBody.atCalls g q else (q,[])
        used := imported ++ used
        reads := reads.insertMany imported
        body := body.push (Body.pack localBody)
        if let some (.linked w) := localBody.decl.nativeLeaf then
          facts := (n,(summaries[w.symbol]?).getD (CallSummary.unknown q.decl.args.length)) :: facts
        pending := dependencies localBody ++ pending
    let records ← recordsFor g (body.toList.flatMap fun q => q.decl.slots.map (·.ty))
    let locals := g.residentEdits.filter (seen.contains ·.1)
    let prices := examined.prices.toList.filter (!reads.contains ·)
    uses := (member,⟨reads.toList,contacts.toList,prices⟩) :: uses
    recipes := {
      symbol := member, roots := [(member,member)], host := false, freshBanks := fresh member, optimize, debugDirs?, runtime := runtime member,
      bodies := body.toList, records,
      residents := locals, effects := facts, imports := used.eraseDups : Recipe} :: recipes
  let mut symbols := Std.HashSet.ofList (recipes.map (·.symbol))
  for entry in exports do
    unless entry.host && wanted entry.symbol do continue
    let root := exportRoot entry
    let q := byName[root]!
    -- A sole host of a plain value leaf owns its definition. Sliced replans
    -- retain the global boundaries, even when other callers are out of view.
    let direct := !boundaries.contains root
    let wrapper := if direct then Body.pack q else (fact root).body
    let inlineBodies ← if entry.headerInline then do
      let closure ← Analysis.Reachable.reachableFromRoots [root] fun n => pure (dependencies byName[n]!)
      closure.mapM fun n => do
        let member := byName[n]!
        let proc := (instances[n]?).map (·.name) |>.getD n
        let context := s!"{entry.symbol} cannot inline '{proc}'"
        unless member.decl.nativeLeaf.all (· matches .ambient _ | .assembly _) do
          throw s!"{context} without a local implementation. Omit this export from native.inline"
        let arity := member.decl.args.length
        for (s,i) in member.decl.slots.zipIdx do
          let formal := i < arity
          let plain := match s.ty with
            | .slice .bytes => true
            | .slice t | .view _ t | .ref t => plainValue t
            | t => t.isByteView || (if n == root && formal then plainValue t else headerValue g.records t)
          unless plain do
            let slot := if formal then "parameter" else "local"
            let label := s.binding.elim s.name FormalBinding.name
            throw s!"{context} with {slot} '{label}' of type '{s.ty.spelling}'. Use repr C for plain boundary records or omit this export from native.inline"
        unless !saves member && (env.getD n 0) &&& 12 == 0 do
          throw s!"{context} with stateful operations. Omit this export from native.inline"
        pure (Body.pack member)
    else pure []
    let records ← recordsFor g ((wrapper :: inlineBodies).flatMap fun b => b.decl.slots.map (·.ty))
    let host := {
      symbol := entry.symbol, roots := [(root,entry.symbol)], host := true, freshBanks := true, optimize, debugDirs?, entryRanges := entry.entryRanges
      runtime := runtime root || q.decl.args.head?.any (·.ty == .owner)
      stateType := (Native.HostABI.stateSlot? wrapper.decl).map (·.ty)
      bodies := [wrapper], records, inlineBodies
      effects := if wrapper.decl.nativeLeaf.isSome then [(root,(fact root).effects)] else []
      residents := [], imports := [] : Recipe}
    if symbols.contains host.symbol then throw s!"duplicate export symbol '{host.symbol}'"
    symbols := symbols.insert host.symbol
    let bodyReads := if entry.headerInline then inlineBodies.map (·.decl.name) else if direct then [root] else []
    uses := (host.symbol,⟨bodyReads,if direct then [] else [root],[]⟩) :: uses
    recipes := host :: recipes
  let reads := if named.isEmpty then names.toList.map Prod.fst else (Std.HashSet.ofList (named.map (·.1.name))).toList
  return {units := recipes, reads, nodes, uses, facts := entries.map fun n => (n, fact n),
          specialized := !named.isEmpty, bankRoots}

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

/-- Redirect direct calls only. Taking the address still names the external ABI. -/
def InlineHost.definition (h : InlineHost) :=
  Native.exportHeader h.fpEnvironment ++ "\n" ++
    s!"#define {h.symbol}(...) VIVE_INLINE_FN({h.symbol})(__VA_ARGS__)\n" ++ h.unit.render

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

def NativeProduct.files (p : NativeProduct) : NativeFiles := ⟨p.code,p.header,p.remarks⟩

def Recipe.prepare (recipe : Recipe) (names := "vv_") : Result (Checked × Native.Lowering) := do
  let sigs := SSA.signatures (recipe.bodies.map (·.decl))
  let graph := ByteLiterals.intern {
    records := recipe.records, procs := recipe.bodies.map (·.open sigs),
    residentEdits := recipe.residents}
  let root := recipe.roots.head!.1
  let effects := Std.HashMap.ofList recipe.effects
  let options : Optimizer.Options := if recipe.optimize then {} else
    {contexts := false, variants := false, differenceBounds := false, loopLowering := false, accesses := false}
  let options := recipe.debugDirs?.elim options fun sourceDirs =>
    options.withDebug {sourceDirs, stepping := !recipe.optimize}
  let l ← Native.Lowering.prepare graph root names (!recipe.freshBanks) (freshBanks := recipe.freshBanks)
    (admittedByteLoans := true) (separate := true) (options := options)
    (imported := fun n k => (effects[n]?).getD (CallSummary.unknown k))
  return (graph, l)

def Recipe.inlineHost? (recipe : Recipe) : Result (Option InlineHost) := do
  if recipe.inlineBodies.isEmpty then return none
  let (root,symbol) := recipe.roots.head!
  let localRecipe := {recipe with bodies := recipe.inlineBodies, effects := []}
  let (graph,l) ← localRecipe.prepare (embeddedPrefix symbol)
  let q ← graph.procedure root
  let wrapper ← Native.HostABI.exportWrapper l.toModule q symbol false true false
    (invalidInputs := recipe.entryRanges.map WordContract.invalidInput)
  let unit ← l.render (wrappers := [wrapper.code])
  return some ⟨symbol,l.fpEnvironment,wrapper,unit⟩

def renderUnit (recipe : Recipe) (graph : Checked) (l : Native.Lowering)
    (types : String) : Result NativeProduct := do
  let (root, symbol) := recipe.roots.head!
  let mut decls := [Native.exportHeader l.fpEnvironment]
  if l.frames.runtime || recipe.runtime then decls := "#include \"vive_frame.h\"" :: decls
  let concurrent := graph.procs.any fun q => Parallel.hasGate q || q.decl.threadSafeForeign ||
    (match q.decl.nativeLeaf with | some (.linked w) => w.parallel | _ => false)
  if concurrent then decls := "#include <pthread.h>" :: decls
  let providers ← Native.checkForeignSymbols l symbol
  let prototypes := providers.map fun (name,shape) => Native.foreignPrototype name shape
  let (wrappers, host, embedded) ← if recipe.host then do
    let q ← graph.procedure root
    let wrapper ← Native.HostABI.exportWrapper l.toModule q symbol concurrent false false
      (invalidInputs := recipe.entryRanges.map WordContract.invalidInput)
    let embedded ← recipe.inlineHost?
    pure ([wrapper.code], some wrapper, embedded)
  else do
    let workers ← recipe.roots.mapM fun (n,s) => publicWorker l n s
    pure (workers, none, none)
  let defs ← l.definitions (some ⟨root, true⟩) (wrappers := wrappers)
  let mut remarks := #[]
  for worker in l.workerFrames do
    for h : pc in [:worker.proc.code.size] do
      if let some a := Optimizer.Access.atInstr worker.proc.code[pc] then
        remarks := remarks.push ⟨worker.proc.decl.name,pc,worker.proc.decl.body[pc]!.location,a.width,worker.toProcedure.inBounds pc⟩
  let code : C.TranslationUnit := ⟨decls ++ [types] ++ l.wordHelpers ++ prototypes, defs⟩
  return ⟨code, host, embedded, remarks⟩

def render (recipe : Recipe) : Result NativeProduct := do
  let (graph, l) ← recipe.prepare
  renderUnit recipe graph l (← l.layout.emit l.graph)

/-- Within one checked link, the local drop function identifies a retained
    store. Share its layout and definition, keeping each entry's admission,
    calling convention and effects independent. -/
def stateProducts (entries : List Recipe) : Result (List NativeProduct) := do
  let mut records : Std.HashMap String Record := {}
  let mut types := []
  let mut state := none
  for entry in entries do
    let [body] := entry.bodies | throw "expected a linked state entry"
    let some slot := Native.HostABI.stateSlot? body.decl | throw "expected a retained store"
    unless entry.host && (body.decl.nativeLeaf matches some (.linked _)) &&
        state.all (· == slot.ty) do throw "incompatible retained store entries"
    state := some slot.ty
    types := body.decl.slots.map (·.ty) ++ types
    for r in entry.records do records := records.insert r.name r
  let graph : Checked := {records := records.toList.map Prod.snd, procs := []}
  let layout ← Native.Layout.make graph types
  let layout := {layout with separate := true}
  let decls ← layout.emit graph
  entries.zipIdx.mapM fun (entry,i) => do
    let (g,l) ← entry.prepare
    -- Each linked proxy is procedure zero in its own single-entry graph.
    let name := l.toModule.symbol entry.roots.head!.1 ++ "_" ++ toString i
    renderUnit entry g {l with layout, debugSymbols := #[name]} (if i == 0 then decls else "")

def renderState (entries : List Recipe) : Result NativeFiles := do
  let products ← stateProducts entries
  return ⟨String.join (products.map (·.code)), some (String.intercalate "\n"
    (products.filterMap (·.header))), #[]⟩

end Vive.Compiler.Package
