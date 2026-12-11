-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Faults
import Vive.Core.CallEffects.Methods
import Vive.Core.CallEffects.Storage
import Vive.Core.Dependents
import Vive.Core.Instantiation.Callees
import Vive.Core.TypeBindings

/-! Propagate unwinding and worker exclusions over ordinary calls. An unresolved
    library call considers every binding. A concrete caller follows only its own
    specialization, including calls forwarded through a generic helper.
    CallEffects.Closure proves that admission is preserved across call edges. -/
namespace Vive.Core

/-- Which open calls can change their effect when their types select another body. -/
structure OpenCallEffects where
  methods : Std.HashMap String ProcedureBindings
  intrinsic : Std.HashSet String
  dependent : Std.HashSet String

structure CallRestrictions where
  names : List String
  instances : List (ProcInstance × Bool) := []
  blocked : Std.HashSet String := .ofList names
  selected : Std.HashMap ProcInstance Bool := .ofList instances
  nativeTypes : Std.HashSet String := {}
  /-- Distinguish intrinsic restrictions from those depending on a selected method. -/
  openEffects : Option OpenCallEffects := none

def CallRestrictions.contains (r : CallRestrictions) (name : String) (types : List Ty) : Bool :=
  r.selected.getD ⟨name, types⟩ (r.blocked.contains name)

/-- A storage provider supplies no concurrency guarantee for implicit
    allocation or disposal. Opaque host views also escape isolation. -/
def CallPolicy.Storage.resolve (records : List Record) : Result (Std.HashSet String) := do
  let roots := seeds records
  if roots.isEmpty then return {}
  return .ofList (← dependents (edges records) roots)

def CallRestrictions.external (effects : CallRestrictions) (types : List Ty) :=
  types.any (CallPolicy.Storage.uses effects.nativeTypes.contains)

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
  if policy != .noFault && d.slots.any (fun s => CallPolicy.nativeInput native s.ty) then
    return some {reason := "storage with an implicit native provider"}
  return none

def CallPolicy.instructionIssue? (policy : CallPolicy) (native : Std.HashSet String)
    (q : CheckedProc) (ins : Instr) (pc : Nat) : Option PolicyViolation :=
  match ins with
  | .step (.call _ ts ..) .. =>
    if policy != .noFault && ts.any (CallPolicy.nativeInput native) then some (PolicyViolation.mk "native type argument" (some pc)) else none
  | .step (.destination _) .. =>
    if policy == .isolated && ins.nonblockingEffect?.isSome then
      some (PolicyViolation.mk "shared destination" (some pc))
    else none
  | .step (.protocol _) .. | .step .choice .. =>
    if policy == .isolated then some (PolicyViolation.mk "protocol or external choice" (some pc)) else none
  | .fault => if q.excludesExplicitFault then none else some (PolicyViolation.mk "reachable fault" (some pc))
  | _ => if (ins.faultArgs []).isSome then some (PolicyViolation.mk "faulting operation" (some pc)) else none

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

def CallPolicy.instanceEdges (p : Checked) (instances : List ProcInstance) : Result (List (ProcInstance × ProcInstance)) :=
  let index := p.proceduresByName
  instances.foldlM (fun edges inst => do
    let calls ← p.indexedCallees index inst
    return calls.foldl (fun acc callee => (inst,callee) :: acc) edges) []

def CallPolicy.decisions (p : Checked) (instances : List ProcInstance) (direct : List String) :
    Result (List (ProcInstance × Bool)) := do
  if instances.isEmpty then return []
  let edges ← instanceEdges p instances
  let seed := Std.HashSet.ofList direct
  let blocked := Std.HashSet.ofList (← dependents edges (instances.filter fun i => seed.contains i.name))
  return instances.map fun i => (i, blocked.contains i)

/-- Conditional permission is an obligation on the selected implementation. -/
inductive EffectVerdict where
  | safe | excluded | conditional
  deriving BEq, Inhabited

def CallRestrictions.bodyEffect (r : CallRestrictions) (f : OpenCallEffects) (name : String) (types : List Ty) : EffectVerdict :=
  match r.selected[ProcInstance.mk name types]? with
  | some result => if result then .excluded else .safe
  | none =>
    if f.intrinsic.contains name then .excluded
    else if f.dependent.contains name then .conditional
    else if r.blocked.contains name then .excluded else .safe

def CallRestrictions.callEffect (r : CallRestrictions) (name : String) (types : List Ty) : EffectVerdict := Id.run do
  let some f := r.openEffects | return if r.contains name types then .excluded else .safe
  if let some b := f.methods[name]? then
    if let some target := b.targets.lookup types then return r.bodyEffect f target []
    if let some target := b.fixedReceiver? types then return r.bodyEffect f target types.tail
    if let some (target,args) := b.familyTarget? types then return r.bodyEffect f target args
    if !b.hasDefault || b.mayOverride types then return .conditional
  return r.bodyEffect f name types

def CallPolicy.openEffects (p : Checked) (direct : List String) (edges : Edges)
    (blocked : Std.HashSet String) : Result (Option OpenCallEffects) := do
  if p.methods.isEmpty then return none
  let choices := Methods.choices p.methods
  if choices.isEmpty then return none
  -- A restriction reached without crossing a method holds for every specialization.
  -- A path crossing an open choice must be checked with the concrete types.
  let dynamic := Std.HashSet.ofList choices
  let fixedEdges := edges.filter fun (caller, _) => !dynamic.contains caller
  let intrinsic ← dependents fixedEdges (direct.filter (!dynamic.contains ·))
  -- Only the defining module can specialize an ordinary generic. The
  -- restriction graph already visits its default and every override.
  -- Extensible methods remain conditional, even through a closed helper.
  let closed := Std.HashSet.ofList <| p.procs.filterMap fun q =>
    if q.decl.isMethod || q.decl.policyDefault then none else some q.decl.name
  let seeds := choices.filter fun n => !closed.contains n || blocked.contains n
  let dependent := Std.HashSet.ofList (← dependents edges seeds)
  let methods := p.methods.filter fun (n,_) => dependent.contains n
  return some ⟨.ofList methods,.ofList intrinsic,dependent⟩

/-- Propagate local exclusions across selected instances and open methods. -/
def CallPolicy.propagate (p : Checked) (instances : List ProcInstance) (native : Std.HashSet String)
    (missing direct : List String) (edges : Edges) : Result CallRestrictions := do
  let names ← dependents edges (missing ++ direct)
  let decisions ← CallPolicy.decisions p instances direct
  let blocked := Std.HashSet.ofList names
  let openEffects ← CallPolicy.openEffects p direct edges blocked
  return {names, blocked, nativeTypes := native, instances := decisions, openEffects}

def Checked.callRestrictions (p : Checked) (instances : List ProcInstance) (policy : CallPolicy) :
    Result CallRestrictions := do
  let native ← policy.native p
  let (missing,edges) := CallPolicy.Methods.collect p.methods
  let (direct,edges) ← CallPolicy.collectBodies policy native p.procs [] edges
  CallPolicy.propagate p instances native missing direct edges

def Checked.faultingProcs (p : Checked) : Result (List String) := do
  return (← p.callRestrictions [] .noFault).names

namespace CallRestrictions

/-- A feasible edge retained when explaining a rejected call. The
    worker and its instantiated types identify the parent body. -/
structure Hop where
  worker : CheckedProc
  caller : ProcInstance
  child : ProcInstance

abbrev Diagnostic := Proc × List Hop × PolicyViolation
abbrev Witness := Proc × List String × PolicyViolation
abbrev Pending := List (ProcInstance × List Hop)

def Diagnostic.witness : Diagnostic → Witness
  | (d,hops,issue) => (d,hops.map (·.worker.decl.sourceName) ++ [d.sourceName],issue)

def advance (r : CallRestrictions) (worker : CheckedProc) (caller : ProcInstance) (parents : List Hop)
    (next : List ProcInstance) (rest : Pending) :=
  next.foldr (fun child pending =>
    if r.callEffect child.name child.types == .excluded then (child,⟨worker,caller,child⟩::parents)::pending
    else pending) rest

def search (r : CallRestrictions) (methods : MethodTable) (policy : CallPolicy) (procs : Std.HashMap String CheckedProc)
    (pending : Pending) (seen : Std.HashSet ProcInstance) : Option (Result Diagnostic) :=
  match pending with
  | [] => none
  | (req,parents)::rest =>
    let i := (methods.select req).toOption.getD req
    if seen.contains i then search r methods policy procs rest seen
    else
      let seen := seen.insert i
      match procs[i.name]? with
      | none => search r methods policy procs rest seen
      | some q =>
        match q.violation? policy r.nativeTypes with
        | .error err => some (.error err)
        | .ok (some why) => some (.ok (q.decl,parents.reverse,why))
        | .ok none =>
          match q.calleesAt i.types with
          | .error err => some (.error err)
          | .ok children => search r methods policy procs (r.advance q i parents children rest) seen
partial_fixpoint

/-- On refusal, follow only the selected edges to the first excluded body.
    Successful queries never construct a path or store diagnostic strings. -/
def diagnostic (r : CallRestrictions) (p : Checked) (policy : CallPolicy) (first : ProcInstance) : Result (Option Diagnostic) :=
  match r.search p.methods policy p.proceduresByName [(first,[])] {} with
  | none => .ok none
  | some result => result.map some

def witness (r : CallRestrictions) (p : Checked) (policy : CallPolicy) (first : ProcInstance) : Result (Option Witness) := do
  return (← r.diagnostic p policy first).map Diagnostic.witness

end CallRestrictions

def CallRestrictions.explain (r : CallRestrictions) (p : Checked) (policy : CallPolicy)
    (first : ProcInstance) : Result String := do
  let some (d,path,why) ← r.witness p policy first | return ""
  let location := why.pc.elim d.location fun i => d.body[i]!.location
  return s!" ({String.intercalate " → " path}, {why.reason} at {location})"

end Vive.Core
