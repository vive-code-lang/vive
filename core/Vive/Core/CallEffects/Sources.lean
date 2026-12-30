-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

/-- Only fixed calls contribute unconditional storage dependencies. An
    exact binding has no remaining type parameters. A competing override
    must first be settled by the caller's existing selection obligation. -/
private def application (methods : MethodLookup) (i : ProcInstance) : Option ProcInstance := do
  guard (!i.types.isEmpty)
  let row := methods.lookup i.name
  let some b := row | return i
  guard (!b.mayOverride i.types)
  match b.choose i.types ProcedureBindings.receiverTarget? with
  | .original => return i
  | .forward w => w.fixedWorker? (methods.lookup w.name)
  | .exact _ | .missing => none

private abbrev Parameter := String × String

/-- A parameter matters if it occurs in a frame, or flows to such a
    parameter at a feasible call (including a driver callback). Recursive
    permutations visit formals, never the product of their actual types. -/
private def project (workers : List CheckedProc) (bindings : MethodTable) :
    String → List Ty → List Ty := Id.run do
  let methods := (bindings.index workers.length).read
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
      let some w := application methods ⟨name,ts⟩ | continue
      for arg in w.types, formal in params.getD w.name [] do
        for (n,_) in TypeGrowth.variables arg do
          calls := ((q.decl.name,n),(w.name,formal)) :: calls
  let needed := Dependents.members calls slots
  return fun name ts => Id.run do
    let some w := application methods ⟨name,ts⟩ | return []
    return ((params.getD w.name []).zip w.types).filterMap fun (n,t) =>
      if needed.contains (w.name,n) then some t else none

def index (records : List Record) (workers : List CheckedProc) (methods : MethodTable) : Index :=
  let inputs := deferredIndex fun _ => project workers methods
  ⟨resolve records, fun n ts => inputs.get n ts⟩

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
