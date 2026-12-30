-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Faults
import Vive.Core.CallEffects.Frontier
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

/-- A symbolic receiver has no selected implementation yet. For the
    possible-flow graph, follow its registered workers at their actual
    arity: a receiver consumes the first argument, a family unpacks it.
    Exact bindings never forward parameters. -/
private def alternatives (methods : MethodLookup) (possible : Bool)
    (i : ProcInstance) : List ProcInstance := Id.run do
  if let some w := application methods possible i then return [w]
  unless possible do return []
  let receiver :: rest := i.types | return []
  let some b := methods.lookup i.name | return []
  if b.hasDefault || i.types.all TypeGrowth.isGround then return []
  let mut workers := []
  for (key,name) in b.receivers do
    if TypeGrowth.isGround receiver && receiver != key then continue
    if (methods.target? name rest).isNone then
      workers := ProcInstance.mk name rest :: workers
  for (name,f) in b.families do
    let args ← match receiver with
      | .named n args => if n == name then pure args else continue
      | .var _ => pure (f.params.map fun _ => receiver)
      | _ => continue
    if (methods.target? f.target args).isNone then
      workers := ProcInstance.mk f.target args :: workers
  return workers

private abbrev Parameter := String × String

/-- A parameter matters if it occurs in a frame, or flows to such a
    parameter at a feasible call (including a driver callback). Recursive
    permutations visit formals, never the product of their actual types. -/
private def project (workers : List CheckedProc) (methods : MethodLookup) (possible : Bool) :
    String → List Ty → List Ty := Id.run do
  let select := alternatives methods possible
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
      for w in select ⟨name,ts⟩ do
        for arg in w.types, formal in params.getD w.name [] do
          for (n,_) in TypeGrowth.variables arg do
            calls := ((q.decl.name,n),(w.name,formal)) :: calls
  let needed := Dependents.members calls slots
  return fun name ts => (select ⟨name,ts⟩).flatMap fun w =>
    ((params.getD w.name []).zip w.types).filterMap fun (n,t) =>
      if needed.contains (w.name,n) then some t else none

private structure Choices where
  variableCalls : Std.HashSet String
  constants : Std.HashSet String
  carries : String → List Ty → Bool
  children : Std.HashMap String (List String × List (String × List Ty))

/-- An exact override can interrupt parameter flow. Record which
    generic paths need selection, including a native argument introduced
    inside a helper rather than supplied in the root request. -/
private def choices (workers : List CheckedProc) (bindings : MethodTable)
    (methods : MethodLookup) (native : Ty → Bool) : Choices := Id.run do
  let mut edges := (Methods.collect bindings).2
  let mut children : Std.HashMap String (List String × List (String × List Ty)) := {}
  let mut sources := []
  let possible := deferredIndex fun _ => project workers methods true
  let carries := fun name (ts : List Ty) => ts.any native && (possible.get name ts).any native
  for q in workers do
    if q.decl.params.isEmpty then continue
    let n := q.decl.name
    -- The local declaration check settles closed sites once, including
    -- any constants hidden behind their selected implementations.
    let sites := (q.callSites.toOption.getD []).filter (!·.2.all TypeGrowth.isGround)
    if sites.isEmpty then continue
    children := children.insert n (q.decl.params,sites)
    for (name,ts) in sites do
      edges := (n,name) :: edges
      if carries name ts then sources := n :: sources
  return ⟨Dependents.members edges (Methods.choices bindings),
          Dependents.members edges sources,carries,children⟩

/-- A native argument matters only if that position can feed storage.
    Other parameters, even those of a stored sibling, are not a reason
    to specialize recursive permutations. -/
private def Choices.relevant (routes : Choices) (i : ProcInstance) :=
  routes.constants.contains i.name || routes.carries i.name i.types

/-- Replay only a narrowed dispatch path. A fixed subtree already
    projects its relevant formals; no concrete walk is needed there.
    Never enter unrelated calls just because a generic has an override. -/
private def selected (routes : Choices) (methods : MethodLookup) (native : Ty → Bool)
    (fixed : String → List Ty → List Ty) (root : ProcInstance) : List Ty :=
  let params := fun n => (routes.children[n]?.map Prod.fst).getD []
  let calls := fun n => if routes.variableCalls.contains n then
      (routes.children[n]?.map Prod.snd).getD [] else []
  let start : Std.HashSet ProcInstance × List Ty := ({},[])
  let result := Analysis.Worklist.run [root] start fun i rest (seen,_) => do
    if seen.contains i then return (rest,(seen,[]))
    -- One actual slot suffices to exclude the worker. Do not expand
    -- the rest of a recursive frontier after finding that witness.
    if let some t := (fixed i.name i.types).find? native then return ([],(seen,[t]))
    unless routes.variableCalls.contains i.name do return (rest,(seen,[]))
    let sites ← dispatchFrontier methods i params (fun n => .ok (calls n))
    let children := sites.filterMap fun request => do
      let child ← application methods false request
      guard (routes.relevant child)
      return child
    return (children ++ rest,(seen.insert i,[]))
  (result.toOption.map Prod.snd).getD []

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
    unless routes.get.variableCalls.contains root.name && routes.get.relevant root do return args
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
