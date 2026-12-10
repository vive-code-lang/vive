-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteInputs
import Vive.Core.CallEffects
import Vive.Core.StorageProvider
import Vive.Core.Instantiation
import Vive.Core.Parallel.Site
import Vive.Core.Check.BankEffects

namespace Vive.Core.CallEnvironment

/-- Per-instruction ABI requirements, before propagation to callers. -/
@[inline] def instructionFlag (arity : Nat) : Instr → Nat
  | .step op .. => if BankEffects.needsBank arity true true op then 1 else match op with
    | .bank _ | .choice | .protocol _ => 8
    -- Bit 1 requires a deterministic FP environment. Ambient leaves
    -- observe the caller's controls and retain their own origin grants.
    | .scalar _ scalar => if scalar.arithmetic then 2 else 0
    | _ => 0
  | _ => 0

@[inline] def providerFlags : Option NativeLeaf → Nat
  | none => 0
  | some leaf =>
    let clobbersFP := if leaf.clobbersFP then 16 else 0
    match leaf with
    | .linked w => (if w.banks then 1 else 0) ||| (if w.fp then 2 else 0) ||| (if w.parallel then 4 else 0) ||| clobbersFP
    | _ => clobbersFP

def localFlags (q : CheckedProc) : Nat :=
  let parallel := if Parallel.hasGate q || q.decl.threadSafeForeign then 4 else 0
  let arity := q.decl.args.length
  q.code.foldl (fun mask ins =>
    let flag := instructionFlag arity ins
    if flag == 0 then mask else mask ||| flag) (parallel ||| providerFlags q.decl.nativeLeaf)

/-- A drop walks owned storage. Loan descriptors and phantom arguments
    have no disposal edges. Build the reverse closure once per graph. -/
def dropTypes (records : List Record) (roots : Unit → List Ty) : Option (Ty → Bool) :=
  if !records.any (fun r => r.disposer.any StorageProvider.clobbersFP) then none else
  let index := Std.HashMap.ofList (records.map fun r => (r.name,r))
  let step := Ty.dropStepWith (fun n => index[n]?)
  let children := fun t => (ParamStep.children step t).toOption.getD []
  let inspect := fun t => (t,children t)
  let add := fun (rows : List (Ty × Ty) × List Ty) (row : Ty × List Ty) =>
    let (t,cs) := row
    let seed := match t with
      | .named n _ => (index[n]?.bind (·.disposer)).any StorageProvider.clobbersFP
      | _ => false
    (cs.foldl (fun es c => (t,c) :: es) rows.1, if seed then t :: rows.2 else rows.2)
  let closure : Result (List Ty) := do
    let graph ← Analysis.Reachable.foldFromRoots (roots ()) inspect (fun row => .ok row.2) add ([],[])
    dependents graph.value.1 graph.value.2
  match closure with
  | .ok [] => none
  | .ok types => some (Std.HashSet.ofList types).contains
  | .error _ => some (fun _ => true)

def graphDrops (p : Checked) : Option (Ty → Bool) :=
  dropTypes p.records fun _ => p.procs.flatMap fun q => q.decl.slots.map (·.ty)

/-- Include implicit fault cleanup. A callee settles the owners it takes. -/
def releasesAt (slots : Array Bool) (cleanup : Cleanup) (pc : Nat) (ins : Instr) : Bool :=
  match ins with
  | .step (.drop i) .. => slots[i]!
  | _ => match ins.faultArgsWith (fun _ _ => true) with
    | none => false
    | some passed => ((cleanup.at? pc).getD []).any (fun i => slots[i]! && !passed.contains i)

def releases (q : CheckedProc) (affected : Ty → Bool) : Bool :=
  let slots := q.decl.slots.toArray.map fun s => affected s.ty
  slots.contains true && (List.range q.code.size).any (fun pc => releasesAt slots q.cleanup pc q.code[pc]!)

def releaseEffect (drops : Option (Ty → Bool)) (q : CheckedProc) :=
  drops.any (releases q)

def workerFlags (drops : Option (Ty → Bool)) (q : CheckedProc) :=
  localFlags q ||| (if releaseEffect drops q then 16 else 0)

/-- Strict FP requirements stop at a driver that supplies the controls.
    Other requirements, including bank access, still cross the callback. -/
def entryCallees (q : CheckedProc) : List String :=
  if q.decl.foreignMode.establishesDefault then [] else (q.callSites.toOption.getD []).map Prod.fst

/-- Direct export needs just the unprotected subgraph of its entry. -/
def entryRequiresFP (graph : Checked) (root : String) : Result Bool := do
  unless graph.procs.any (·.decl.foreignMode.establishesDefault) do return true
  let index := graph.proceduresByName
  let found ← Analysis.Reachable.foldFromRoots [root] (fun n => index[n]!)
    (fun q => pure (entryCallees q)) (fun strict q => strict || (localFlags q).testBit 1) false
  return found.value

/-- Without methods the same callees apply for every choice of arguments.
    Otherwise use the instances reached from the concrete entries. -/
def lenders (p : Checked) (instances : List ProcInstance) : List ProcInstance :=
  let drivers := p.procs.filterMap fun q =>
    if q.decl.foreignMode.lendsControls then some q.decl.name else none
  if drivers.isEmpty || p.methods.isEmpty then drivers.map (ProcInstance.mk · []) else
    let names := Std.HashSet.ofList drivers
    instances.filter fun i => names.contains i.name

private def checkReleases (p : Checked) (instances : Std.HashSet ProcInstance) : Result Unit := do
  let index := p.proceduresByName
  let slots := fun (inst : ProcInstance) =>
    let d := index[inst.name]!.decl
    d.slots.map (fun s => s.ty.subst (d.params.zip inst.types))
  if let some affects := dropTypes p.records (fun _ => instances.toList.flatMap slots) then
    for inst in instances do
      let q := index[inst.name]!
      let bindings := q.decl.params.zip inst.types
      if releases q (fun ty => affects (ty.subst bindings)) then
        throw s!"{q.decl.location}: callback body {q.decl.name} releases storage that may change floating-point controls"

/-- Share local requirements with package publication. At admission, follow
    type arguments to the selected methods. All drivers share one traversal
    and inspect each distinct body once. -/
def checkCallbacks (p : Checked) (instances : List ProcInstance) : Result Unit := do
  let roots := lenders p instances
  if roots.isEmpty then return
  let callees := p.indexedCallees p.proceduresByName
  let targets ← roots.mapM callees
  let visited ← Analysis.Reachable.foldFromRoots targets.flatten id callees
    (fun (uses : Std.HashSet String) i => uses.insert i.name) {}
  checkReleases p visited.members
  p.procs.forM fun q => do
    if visited.value.contains q.decl.name then
      let flags := localFlags q
      -- Deterministic arithmetic, a parallel region or an opaque provider.
      if flags.testBit 1 || flags.testBit 2 || flags.testBit 4 then
        throw s!"{q.decl.location}: callback body {q.decl.name} requires independent floating-point controls"

/-- Check each loan on the selected callback's concrete descriptor plan.
    A generic captured context requests logical instances even without methods. -/
def checkLoans (source safety : Checked) (initial concrete : List ProcInstance) : Result Unit := do
  unless source.procs.any (·.decl.callbackLoans) do return
  let index := source.proceduresByName
  let instances := if !initial.isEmpty then initial else source.procs.filterMap fun q =>
    if q.decl.params.isEmpty then some (ProcInstance.mk q.decl.name []) else none
  let names := Std.HashMap.ofList (initial.zip (concrete.map (·.name)))
  let kept := ByteInputs.index (ByteInputs.build safety)
  for driver in instances do
    let d := index[driver.name]!.decl
    unless d.callbackLoans do continue
    let (name,types) := d.callback.get!
    let bindings := d.params.zip driver.types
    let receiver := d.args.head!.ty.subst bindings
    let start := if receiver.isLoanDescriptor then 0 else 1
    let callback ← source.selectMethod (ProcInstance.ofCall name types bindings)
    let positions := Std.HashSet.ofList (kept.getD (names.getD callback callback.name) [])
    for i in [start:d.callbackPrefix] do
      unless positions.contains i do
        throw s!"callback {callback.name} must preserve its captured loan descriptor at argument {i+1}"

end Vive.Core.CallEnvironment
