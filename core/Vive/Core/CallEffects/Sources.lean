-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Faults
import Vive.Core.CallEffects.Methods
import Vive.Core.CallEffects.Storage
import Vive.Core.Dependents
import Vive.Core.IR.BodyFlow

/-! Direct policy exclusions and the names of their transitive callers. -/
namespace Vive.Core

/-- A storage provider supplies no concurrency guarantee for implicit
    allocation or disposal. Opaque host views also escape isolation. -/
def CallPolicy.Storage.resolve (records : List Record) : Result (Std.HashSet String) := do
  let roots := seeds records
  if roots.isEmpty then return {}
  return .ofList (← dependents (edges records) roots)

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

abbrev CallPolicy.nativeInput (native : Std.HashSet String) (t : Ty) := CallPolicy.Storage.uses native.contains t

def CallPolicy.declarationIssue? (policy : CallPolicy) (native : Std.HashSet String)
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
  if policy != .noFault && (d.args.any externalSlot || d.locals.any externalSlot) then
    return some {reason := "storage with an implicit native provider"}
  return none

@[inline] def CallPolicy.instructionIssue? (policy : CallPolicy) (native : Std.HashSet String)
    (q : CheckedProc) (ins : Instr) (pc : Nat) : Option PolicyViolation :=
  let issue := fun reason => some (PolicyViolation.mk reason (some pc))
  match ins with
  | .step (.call _ ts ..) .. =>
    if policy != .noFault && ts.any (CallPolicy.nativeInput native) then issue "native type argument" else none
  | .step (.destination _) .. =>
    if policy == .isolated && ins.nonblockingEffect?.isSome then issue "shared destination" else none
  | .step (.protocol _) .. | .step .choice .. =>
    if policy == .isolated then issue "protocol or external choice" else none
  | .fault => if q.excludesExplicitFault then none else issue "reachable fault"
  | _ => if (ins.faultArgs []).isSome then issue "faulting operation" else none

def CheckedProc.violation? (q : CheckedProc) (policy : CallPolicy)
    (native : Std.HashSet String) : Result (Option PolicyViolation) := do
  if let some issue := policy.declarationIssue? native q.decl then return some issue
  return (← q.filterMapReachable (policy.instructionIssue? native q)).head?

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

def CallPolicy.collectBodies (policy : CallPolicy) (native : Std.HashSet String) :
    List CheckedProc → List String → Edges → Result (List String × Edges) :=
  CallPolicy.collect fun q direct => do
    let issue ← q.violation? policy native
    return if issue.isSome then q.decl.name :: direct else direct

def CallPolicy.native (policy : CallPolicy) (p : Checked) :=
  if policy == .noFault then pure {} else CallPolicy.Storage.resolve p.records

/-- Local exclusions and the feasible edges that propagate them. An
    unbound method blocks its callers even without a concrete violation. -/
structure CallPolicy.Sources where
  native : Std.HashSet String
  missing : List String
  direct : List String
  edges : Edges

def CallPolicy.sources (policy : CallPolicy) (p : Checked) : Result Sources := do
  let native ← policy.native p
  let (missing,edges) := CallPolicy.Methods.collect p.methods
  let (direct,edges) ← CallPolicy.collectBodies policy native p.procs [] edges
  return ⟨native,missing,direct,edges⟩

def CallPolicy.Sources.names (s : Sources) : Result (List String) :=
  dependents s.edges (s.missing ++ s.direct)

/-- For clients that need only procedure names, stop before resolving
    instance permissions and open generic effects. -/
def Checked.excludedProcs (p : Checked) (policy : CallPolicy) : Result (List String) := do
  (← policy.sources p).names

def Checked.faultingProcs (p : Checked) := p.excludedProcs .noFault

end Vive.Core
