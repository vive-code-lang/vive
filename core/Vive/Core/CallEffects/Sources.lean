-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Core.CallEffects.Faults
import Vive.Core.CallEffects.Methods
import Vive.Core.CallEffects.Storage
import Vive.Core.Dependents
import Vive.Core.IR.BodyFlow
import Vive.Core.Instantiation.MethodIndex
import Vive.Core.TypeBindings
import Vive.Core.TypeGrowth.Variables

/-! Direct policy exclusions and the names of their transitive callers. -/
namespace Vive.Core

/-- A storage provider supplies no concurrency guarantee for implicit
    allocation or disposal. Opaque host views also escape isolation. -/
def CallPolicy.Storage.resolve (records : List Record) : Std.HashSet String :=
  let roots := seeds records
  if roots.isEmpty then {} else Dependents.members (edges records) roots

namespace CallPolicy.Storage

/-- A call obligation uses only fixed dependencies. For a declaration's
    unconditional promises, a default which can still run also matters.
    An actual exact match erases the key in either case. -/
private def application (methods : MethodLookup) (possible : Bool)
    (i : ProcInstance) : Option ProcInstance := do
  guard (!i.types.isEmpty)
  let some b := methods.lookup i.name | return i
  guard (possible || !b.mayOverride i.types)
  match (b.choose i.types ProcedureBindings.receiverTarget?).enter methods.target? with
  | .original => return i
  | .forward w =>
    guard (possible || !(methods.lookup w.name).any (·.mayOverride w.types))
    return w
  | .exact _ | .missing => none

private abbrev Parameter := String × String

/-- A parameter matters if it occurs in a frame, or flows to such a
    parameter at a feasible call (including a driver callback). Recursive
    permutations visit formals, never the product of their actual types. -/
private def project (workers : List CheckedProc) (methods : MethodLookup) (possible : Bool) :
    String → List Ty → List Ty := Id.run do
  let select := application methods possible
  let params := Std.HashMap.ofList (workers.map fun q => (q.decl.name,q.decl.params))
  let mut slots : List Parameter := []
  let mut calls : List (Parameter × Parameter) := []
  for q in workers do
    if q.decl.params.isEmpty then continue
    for slot in q.decl.slots do
      for (n,_) in TypeGrowth.variables slot.ty do
        slots := (q.decl.name,n) :: slots
    -- Collection itself propagates a body-flow failure to the caller.
    for (name,ts) in q.callSites.toOption.getD [] do
      let some w := select ⟨name,ts⟩ | continue
      for arg in w.types, formal in params.getD w.name [] do
        for (n,_) in TypeGrowth.variables arg do
          calls := ((q.decl.name,n),(w.name,formal)) :: calls
  let needed := Dependents.members calls slots
  return fun name ts => Id.run do
    let some w := select ⟨name,ts⟩ | return []
    return ((params.getD w.name []).zip w.types).filterMap fun (n,t) =>
      if needed.contains (w.name,n) then some t else none

private structure Choices where
  variableCalls : Std.HashSet String
  constants : Std.HashSet String
  children : Std.HashMap String (List String × List (String × List Ty))

/-- An exact override can interrupt parameter flow. Record which
    generic paths need selection, including a native argument introduced
    inside a helper rather than supplied in the root request. -/
private def choices (workers : List CheckedProc) (bindings : MethodTable)
    (methods : MethodLookup) (native : Ty → Bool) : Choices := Id.run do
  let mut edges := (Methods.collect bindings).2
  let mut children : Std.HashMap String (List String × List (String × List Ty)) := {}
  let mut sources := []
  let mut frames := []
  let possible := deferredIndex fun _ => project workers methods true
  for q in workers do
    if q.decl.params.isEmpty then continue
    let n := q.decl.name
    if q.decl.slots.any (fun slot => !TypeGrowth.isGround slot.ty) then
      frames := n :: frames
    let sites := (q.callSites.toOption.getD []).filter (!·.2.isEmpty)
    if sites.isEmpty then continue
    children := children.insert n (q.decl.params,sites)
    for (name,ts) in sites do
      edges := (n,name) :: edges
      if ts.any native && (possible.get name ts).any native then
        sources := n :: sources
  -- A selector with no path to a parameterized slot cannot change
  -- storage, even if its caller permutes every argument recursively.
  let stores := Dependents.members edges frames
  let varying := (Methods.choices bindings).filter stores.contains
  return ⟨Dependents.members edges varying,Dependents.members edges sources,children⟩

/-- Replay only a narrowed dispatch path. A fixed subtree already
    projects its relevant formals; no concrete walk is needed there.
    Never enter unrelated calls just because a generic has an override. -/
private def selected (routes : Choices) (methods : MethodLookup) (native : Ty → Bool)
    (fixed : String → List Ty → List Ty) (root : ProcInstance) : List Ty :=
  let next : ProcInstance → Result (List ProcInstance) := fun i => .ok <| Id.run do
    unless routes.variableCalls.contains i.name do return []
    let some (params,sites) := routes.children[i.name]? | return []
    let env := params.zip i.types
    return sites.filterMap fun (name,ts) => do
      let child ← application methods false (.ofCall name ts env)
      guard (child.types.any native || routes.constants.contains child.name)
      return child
  (Analysis.Reachable.collectFromRoots [root] id next fun i =>
    (fixed i.name i.types).filter native).toOption.getD []

def index (records : List Record) (workers : List CheckedProc) (bindings : MethodTable) : Index :=
  let providers := resolve records
  let native := uses providers.contains
  let methods := (bindings.index workers.length).read
  let fixed := deferredIndex fun _ => project workers methods false
  let routes := deferredIndex fun _ => choices workers bindings methods native
  let pending : Thunk (Std.HashSet String) :=
    if bindings.isEmpty then Thunk.pure {} else deferredIndex fun _ => routes.get.constants
  let inputs := fun n ts => Id.run do
    let args := fixed.get n ts
    if bindings.isEmpty || args.any native || !ts.all TypeGrowth.isGround then return args
    let some root := application methods false ⟨n,ts⟩ | return []
    unless routes.get.variableCalls.contains root.name do return args
    return selected routes.get methods native fixed.get root
  ⟨providers,inputs,pending⟩

end CallPolicy.Storage

/-- Stronger policies include every exclusion of the weaker ones. -/
inductive CallPolicy where
  | noFault | concurrent | isolated
  deriving BEq, Inhabited

structure PolicyViolation where
  reason : String
  pc : Option Nat := none

/-- An atomic membership operation communicates through its arena without waiting. -/
def Instr.nonblockingEffect? : Instr → Option (String × Nat)
  | .step (.destination (.claim _ view _)) .. => some ("slots.claim", view)
  | .step (.destination (.fill view ..)) .. => some ("slots.fill", view)
  | .step (.destination (.cancel view _)) .. => some ("slots.cancel", view)
  | _ => none

abbrev CallPolicy.nativeInput (native : Storage.Index) (t : Ty) := Storage.uses native.providers.contains t

def CallPolicy.declarationIssue? (policy : CallPolicy) (native : Storage.Index)
    (d : Proc) : Option PolicyViolation := Id.run do
  if d.nativeFault then
    let reason := if !d.lendsStore then "imported worker can fault" else
      match d.firstOwnerEdit?.bind (d.args[·]?) with
      | some slot => s!"open edit of '{slot.name}' ({slot.ty.spelling}) can propagate a worker fault"
      | none => "open store edit can propagate a worker fault"
    return some {reason}
  if let some (.linked w) := d.nativeLeaf then
    if policy != .noFault && !w.workerSafe then return some {reason := "imported worker lacks concurrent-call permission"}
    if policy == .isolated && !w.isolated then return some {reason := "imported worker is not isolated"}
  else if d.nativeLeaf.isSome then
    if policy == .isolated then return some {reason := "native provider"}
    if policy == .concurrent && !d.threadSafeForeign then return some {reason := "provider lacks threadsafe permission"}
  if policy == .isolated && d.capabilities.used then return some {reason := "protocol authority"}
  let externalSlot := fun s : Slot => CallPolicy.nativeInput native s.ty
  if policy != .noFault && (d.args.any externalSlot || d.locals.any externalSlot ||
      d.callback.any fun (n,ts) => native.external n ts) then
    return some {reason := "storage with an implicit native provider"}
  return none

@[inline] def CallPolicy.instructionIssue? (policy : CallPolicy) (native : Storage.Index)
    (ins : Instr) (pc : Nat) : Option PolicyViolation :=
  let issue := fun reason => some (PolicyViolation.mk reason (some pc))
  match ins with
  | .step (.call name ts ..) .. =>
    if policy != .noFault && native.external name ts then issue "storage with an implicit native provider" else none
  | .step (.destination _) .. =>
    if policy == .isolated && ins.nonblockingEffect?.isSome then issue "shared destination" else none
  | .step (.protocol _) .. | .step .choice .. =>
    if policy == .isolated then issue "protocol or external choice" else none
  | .fault => issue "reachable fault"
  | _ => if (ins.faultArgs {}).isSome then issue "faulting operation" else none

def CheckedProc.violation? (q : CheckedProc) (policy : CallPolicy)
    (native : CallPolicy.Storage.Index) : Result (Option PolicyViolation) := do
  if let some issue := policy.declarationIssue? native q.decl then return some issue
  q.firstReachable? (policy.instructionIssue? native)

private abbrev Edges := List (String × String)

/-- Inspect each checked body and retain the same feasible edges for any
    policy query. -/
@[specialize] def CallPolicy.collect (inspect : CheckedProc → σ → Result σ) :
    List CheckedProc → σ → Edges → Result (σ × Edges)
  | [], seeds, edges => .ok (seeds,edges)
  | q :: rest, seeds, edges => do
    let seeds ← inspect q seeds
    let calls ← q.callSites
    CallPolicy.collect inspect rest seeds (calls.map (fun c => (q.decl.name,c.1)) ++ edges)

def CallPolicy.collectBodies (policy : CallPolicy) (native : Storage.Index) :
    List CheckedProc → List String → Edges → Result (List String × Edges) :=
  CallPolicy.collect fun q direct => do
    let issue ← q.violation? policy native
    return if issue.isSome then q.decl.name :: direct else direct

def CallPolicy.native (policy : CallPolicy) (p : Checked) : Storage.Index :=
  if policy == .noFault then {} else Storage.index p.records p.procs p.methods

/-- Local exclusions and the feasible edges that propagate them. An
    unbound method blocks its callers even without a concrete violation. -/
structure CallPolicy.Sources where
  native : CallPolicy.Storage.Index
  missing : List String
  direct : List String
  edges : Edges

def CallPolicy.sources (policy : CallPolicy) (p : Checked) : Result Sources := do
  let native := policy.native p
  let (missing,edges) := CallPolicy.Methods.collect p.methods
  let (direct,edges) ← CallPolicy.collectBodies policy native p.procs [] edges
  return ⟨native,missing,direct,edges⟩

def CallPolicy.Sources.blocked (s : Sources) :=
  Dependents.members s.edges (s.missing ++ s.direct)

/-- For clients that need only procedure names, stop before resolving
    instance permissions and open generic effects. -/
def Checked.excludedProcs (p : Checked) (policy : CallPolicy) : Result (Std.HashSet String) := do
  return (← policy.sources p).blocked

def Checked.faultingProcs (p : Checked) := p.excludedProcs .noFault

end Vive.Core
