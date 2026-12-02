-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Compiler.Package.Admission
import Vive.Compiler.Package.Refinements
import Vive.Core.Native
import Vive.Core.Optimize.ImportBody
import Vive.Compiler.Package.LoopBodies

namespace Vive.Compiler.Package
open Core Lean

structure Export where
  name : String
  symbol : String
  host : Bool := true
  entryRanges : List WordContract := []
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
  deriving ToJson, FromJson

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

/-- The ordinary call graph ends at a precompiled worker. Its object index
    names the native symbols that still need a separately linkable definition. -/
private def nativeReferences (byName : Std.HashMap String CheckedProc) (workers : Std.HashSet String)
    (objects : Std.HashMap String (List String)) : Std.HashSet String := Id.run do
  if objects.isEmpty then return {}
  let mut pending := []
  for (_,q) in byName do
    if let some (.linked w) := q.decl.nativeLeaf then pending := w.symbol :: pending
  let mut seen := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    unless workers.contains n do pending := objects.getD n [] ++ pending
  return seen

/-- Count distinct owning procedures before optional body imports. Several
    calls from one procedure and a helper's own recursion keep the same owner. -/
private def objectRoots (byName : Std.HashMap String CheckedProc) (workers : List String) (exports : List String)
    (dependencies : CheckedProc → List String) (objects : Std.HashMap String (List String))
    (closed : Bool) : List String := Id.run do
  let materialized := Std.HashSet.ofList workers
  let required := (nativeReferences byName materialized objects).insertMany exports
  -- Compiler-generated local bodies inherit their concrete caller. A second
  -- caller changes their owner to none, which propagates sharing to their callees.
  let mut callers : Std.HashMap String (Option String) := {}
  let mut pending := workers.map fun n => (n, some n)
  while !pending.isEmpty do
    let (name, owner) := pending.head!
    pending := pending.tail!
    for n in dependencies byName[name]! do
      if owner == some n then continue
      let mut next := owner
      if let some previous := callers[n]? then
        if previous.isNone || previous == owner then continue
        next := none
      callers := callers.insert n next
      unless materialized.contains n do pending := (n,next) :: pending
  return workers.filter fun n =>
    (!closed && !byName[n]!.decl.isPrivate) || required.contains n || callers[n]?.join.isNone

private def recordsFor (program : Checked) (roots : List Ty) : Result (List Record) := do
  let types ← Native.reachableTypes program roots
  let required := Std.HashSet.ofList ((types.filterMap fun | .named n _ => some n | _ => none) ++
    (HostView.schema program.records types).map (·.name))
  return program.records.filter (required.contains ·.name)

def plan (program : Checked) (exports : List Export) (trusted : List String)
    (summaries : Std.HashMap String CallSummary := {}) (optimize := true)
    (objects : Std.HashMap String (List String) := {}) (archiveWorkers : Std.HashSet String := {})
    (debugDirs? : Option (List (String × String)) := none) (closed := false) :
    Result (List Recipe × List String) := do
  let (g,named) ← program.specializeRoots (exports.map (·.name))
  checkForeignOrigins g trusted
  checkNativeOrigins g trusted
  let links := Std.HashMap.ofList (named.map fun (i,n) => (n,i))
  let providers ← selectedProviders program named
  let originalBodies := program.proceduresByName
  let mut names := {}
  let mut workers := []
  let mut published := []
  for q in g.procs do
    if !named.isEmpty && !links.contains q.decl.name then continue
    let inst := links[q.decl.name]?.getD ⟨q.decl.name,[]⟩
    if let some original := originalBodies[inst.name]? then
      let n := workerSymbol program.records original inst (if inst.types.isEmpty then [] else (providers.getD q.decl.name []).mergeSort)
      names := names.insert q.decl.name n
      if q.decl.nativeLeaf.isNone then
        workers := n :: workers
        if archiveWorkers.contains inst.name then published := n :: published
  let change := fun (n : String) => names.getD n n
  let sigs := SSA.signatures <| g.procs.map fun q => {q.decl with name := change q.decl.name}
  let g := {g with
    procs := g.procs.map (rename · names sigs)
    residentEdits := g.residentEdits.map fun (n,e) => (change n,{e with target := change e.target})}
  let byName := g.proceduresByName
  let input := InputPlan.analyze g
  let effects := EffectPlan.build g input {
    lookup := fun n k => (summaries[n]?).getD (CallSummary.unknown k)
    isCallback := (HostView.ABI.direct none).isCallback }
  let faulty ← g.faultingProcs
  let env := environment g
  let grants ← originGrants g
  let unsafeWorkers := Std.HashSet.ofList (← g.callRestrictions [] true).names
  let interacting := Std.HashSet.ofList (← g.callRestrictions [] true true).names
  -- A closed executable starts with empty banks. No separate object can
  -- introduce a saved value unless its ABI already advertises bank access.
  -- Open workers must accept saves and allocation identities from callers.
  let freshBanks := closed && !g.procs.any fun q =>
    (match q.decl.nativeLeaf with | some (.linked w) => w.banks | _ => false) ||
    q.code.any (· matches .step (.bank (.save ..)) .. | .step (.bank (.restore ..)) ..)
  let abi := fun n =>
    let flags := env.getD n 0
    (⟨n, input.getD n [], scalarPermissions g byName[n]!, faulty.contains n, !freshBanks && flags.testBit 0, flags.testBit 1, flags.testBit 2, !unsafeWorkers.contains n, !interacting.contains n, grants.getD n []⟩ : LinkedWorker)
  let residents := Std.HashMap.ofList g.residentEdits
  let dependencies := fun (q : CheckedProc) => calls q ++ (residents[q.decl.name]?).toList.map (·.target)
  let exportRoot := fun (entry : Export) => change <| (named.lookup ⟨entry.name,[]⟩).getD entry.name
  let entries := objectRoots byName workers (published ++ exports.map exportRoot) dependencies objects closed
  let boundaries := Std.HashSet.ofList entries
  let mut recipes := []
  for member in entries do
    let copies := if optimize then loopBodies byName dependencies boundaries member else {}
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
        body := body.push (opaqueBody q (abi n))
        facts := (n,effects.summary n q.decl.args.length) :: facts
      else
        if shared then used := n :: used
        -- Keep a distinct definition for Clang to record the inline call chain.
        let (localBody,imported) := if optimize && debugDirs?.isNone then Optimizer.ImportBody.atCalls g q else (q,[])
        used := imported ++ used
        body := body.push localBody
        if let some (.linked w) := localBody.decl.nativeLeaf then
          facts := (n,(summaries[w.symbol]?).getD (CallSummary.unknown q.decl.args.length)) :: facts
        pending := dependencies localBody ++ pending
    let records ← recordsFor g (body.toList.flatMap fun q => q.decl.slots.map (·.ty))
    let locals := g.residentEdits.filter (seen.contains ·.1)
    recipes := {
      symbol := member, roots := [(member,member)], host := false, freshBanks, optimize, debugDirs?, runtime := (env.getD member 0) &&& 9 != 0,
      bodies := body.toList.map Body.pack, records,
      residents := locals, effects := facts, imports := used.eraseDups : Recipe} :: recipes
  let mut symbols := Std.HashSet.ofList (recipes.map (·.symbol))
  for entry in exports do
    unless entry.host do continue
    let root := exportRoot entry
    let q := byName[root]!
    let reachable ← g.reachableInstances root
    Capabilities.checkCallable {g with procs := reachable.map fun i => byName[i.name]!}
    let wrapper := if q.decl.nativeLeaf.isSome then q else opaqueBody q (abi root)
    let records ← recordsFor g (wrapper.decl.slots.map (·.ty))
    let host := {
      symbol := entry.symbol, roots := [(root,entry.symbol)], host := true, freshBanks := true, optimize, debugDirs?, entryRanges := entry.entryRanges
      runtime := (env.getD root 0) &&& 9 != 0 || q.decl.args.head?.any (·.ty == .owner)
      bodies := [Body.pack wrapper], records
      effects := [(root,effects.summary root)], residents := [], imports := [] : Recipe}
    if symbols.contains host.symbol then throw s!"duplicate export symbol '{host.symbol}'"
    symbols := symbols.insert host.symbol
    recipes := host :: recipes
  let reads := if named.isEmpty then (names.toList.map Prod.fst) else (named.map (·.1.name)).eraseDups
  return (recipes,reads)

private def publicWorker (l : Native.Lowering) (n symbol : String) : Result String := do
  let q ← l.graph.procedure n
  let args := q.decl.args.zipIdx
  let formal := "struct vive_row *const *banks" :: args.map fun (_,i) => s!"void *a{i}"
  let actuals := args.map fun (s,i) =>
    (if (l.inputs.getD n []).contains i then "*" else "") ++ "((" ++ l.layout.ctype s.ty ++ s!" *)a{i})"
  let actuals := (if l.frames.banked n then ["banks"] else []) ++ actuals
  return "struct vive_row;\nint " ++ symbol ++ "(" ++ String.intercalate ", " formal ++ ") {\n  return " ++
    l.toModule.symbol n ++ "(" ++ String.intercalate ", " actuals ++ ");\n}"

structure AccessRemark where
  procedure : String
  pc : Nat
  location : String
  width : Nat
  proved : Bool
  deriving ToJson

structure NativeProduct where
  code : String
  header : Option String
  remarks : Array AccessRemark

def render (recipe : Recipe) : Result NativeProduct := do
  let sigs := SSA.signatures (recipe.bodies.map (·.decl))
  let graph := ByteLiterals.intern {
    records := recipe.records, procs := recipe.bodies.map (·.open sigs),
    residentEdits := recipe.residents}
  let (root, symbol) := recipe.roots.head!
  let effects := Std.HashMap.ofList recipe.effects
  let options : Optimizer.Options := if recipe.optimize then {} else
    {contexts := false, variants := false, differenceBounds := false, loopLowering := false, accesses := false}
  let options := recipe.debugDirs?.elim options fun sourceDirs =>
    options.withDebug {sourceDirs, stepping := !recipe.optimize}
  let l ← Native.Lowering.prepare graph root "vv_" (!recipe.freshBanks) (freshBanks := recipe.freshBanks)
    (admittedByteLoans := true) (separate := true) (options := options)
    (imported := fun n k => (effects[n]?).getD (CallSummary.unknown k))
  let mut decls := [Native.exportHeader l.fpEnvironment]
  if l.frames.runtime || recipe.runtime then decls := "#include \"vive_frame.h\"" :: decls
  let concurrent := graph.procs.any fun q => Parallel.hasGate q || q.decl.threadSafeForeign ||
    (match q.decl.nativeLeaf with | some (.linked w) => w.parallel | _ => false)
  if concurrent then decls := "#include <pthread.h>" :: decls
  let providers ← Native.checkForeignSymbols l symbol
  let prototypes := providers.map fun (name,shape) => Native.foreignPrototype name shape
  let unit ← l.render
  let (wrappers, header) ← if recipe.host then do
    let q ← graph.procedure root
    let wrapper ← Native.HostABI.exportWrapper l.toModule q symbol concurrent false false
      (invalidInputs := recipe.entryRanges.map WordContract.invalidInput)
    pure ([wrapper.code], some wrapper.publicHeader)
  else do
    let workers ← recipe.roots.mapM fun (n,s) => publicWorker l n s
    pure (workers, none)
  let mut remarks := #[]
  for worker in l.workerFrames do
    for h : pc in [:worker.proc.code.size] do
      if let some a := Optimizer.Access.atInstr worker.proc.code[pc] then
        remarks := remarks.push ⟨worker.proc.decl.name,pc,worker.proc.decl.body[pc]!.location,a.width,worker.toProcedure.inBounds pc⟩
  let code := {unit with declarations := decls ++ unit.declarations ++ prototypes, definitions := unit.definitions ++ wrappers}
  return ⟨code.render, header, remarks⟩

end Vive.Compiler.Package
