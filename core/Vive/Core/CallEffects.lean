-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Sources
import Vive.Core.CallEffects.Restrictions
import Vive.Core.Instantiation.Callees

/-! Propagate unwinding and worker exclusions over ordinary calls. An unresolved
    library call considers every binding. A concrete caller follows only its own
    specialization, including calls forwarded through a generic helper.
    CallEffects.Closure proves that admission is preserved across call edges. -/
namespace Vive.Core

def CallPolicy.instanceEdges (p : Checked) (instances : List ProcInstance) : Result (List (ProcInstance × ProcInstance)) :=
  let index := p.proceduresByName
  let methods := p.methodReader instances.length
  instances.foldlM (fun edges inst => do
    let calls ← p.indexedCallees index inst methods.select
    return calls.foldl (fun acc callee => (inst,callee) :: acc) edges) []

def CallPolicy.decisions (p : Checked) (instances : List ProcInstance) (direct : List String) :
    Result (List (ProcInstance × Bool)) := do
  if instances.isEmpty then return []
  let edges ← instanceEdges p instances
  let seed := Std.HashSet.ofList direct
  let blocked := Dependents.members edges (instances.filter fun i => seed.contains i.name)
  return instances.map fun i => (i, blocked.contains i)

def CallPolicy.openEffects (p : Checked) (direct : List String) (edges : List (String × String))
    (blocked : Std.HashSet String) : Option OpenCallEffects := Id.run do
  if p.methods.isEmpty then return none
  let choices := Methods.choices p.methods
  if choices.isEmpty then return none
  -- A restriction reached without crossing a method holds for every specialization.
  -- A path crossing an open choice must be checked with the concrete types.
  let dynamic := Std.HashSet.ofList choices
  let fixedEdges := edges.filter fun (caller, _) => !dynamic.contains caller
  let intrinsic := Dependents.members fixedEdges (direct.filter (!dynamic.contains ·))
  -- Only the defining module can specialize an ordinary generic. The
  -- restriction graph already visits its default and every override.
  -- Extensible methods remain conditional, even through a closed helper.
  let closed := Std.HashSet.ofList <| p.procs.filterMap fun q =>
    if q.decl.isMethod || q.decl.policyDefault then none else some q.decl.name
  let seeds := choices.filter fun n => !closed.contains n || blocked.contains n
  let dependent := Dependents.members edges seeds
  let methods := p.methods.filter fun (n,_) => dependent.contains n
  return some ⟨.ofList methods,intrinsic,dependent⟩

/-- Keep the dependency index with the admission batch. Many permits can
    inspect the same helpers, but they all see the same checked edges. -/
private def plainTransfers (p : Checked) (edges : List (String × String)) :=
  deferredIndex fun _ => Id.run do
    let mut roots := CallPolicy.Methods.choices p.methods
    for q in p.procs do
      if q.decl.nativeLeaf.isSome || q.code.any (·.nonblockingEffect?.isSome) then
        roots := q.decl.name :: roots
    let dependent := Dependents.members edges roots
    return fun name => !dependent.contains name

/-- Propagate local exclusions across selected instances and open methods. -/
def CallPolicy.propagate (p : Checked) (instances : List ProcInstance) (s : Sources) : Result CallRestrictions := do
  let decisions ← CallPolicy.decisions p instances s.direct
  let blocked := s.blocked
  let openEffects := CallPolicy.openEffects p s.direct s.edges blocked
  return {blocked, nativeTypes := s.native, instances := decisions, openEffects,
          plainTransfer := plainTransfers p s.edges}

def Checked.callRestrictions (p : Checked) (instances : List ProcInstance) (policy : CallPolicy) :
    Result CallRestrictions := do
  CallPolicy.propagate p instances (← policy.sources p)

/-- A written guard can name a concrete call outside the executable
    instance set. Check its selected bodies without granting an open
    package promise or adding the dormant call to code generation. -/
def CallRestrictions.writtenEffect (r : CallRestrictions) (program : Checked)
    (procs : Std.HashMap String CheckedProc) (policy : CallPolicy) (app : ProcInstance) :
    EffectVerdict := Id.run do
  let verdict := r.callEffect app.name app.types
  unless verdict == .conditional && app.types.all TypeGrowth.isGround do return verdict
  let methods := (program.methods.index procs.size).read
  let params := fun n => procs[n]?.elim [] (·.decl.params)
  let calls := fun n => do
    let some q := procs[n]? | throw s!"unknown procedure '{n}'"
    q.callSites
  let issue := fun name => procs[name]?.bind fun q => (q.violation? policy r.nativeTypes).toOption.join
  let needed := fun (i : ProcInstance) => Id.run do
    if r.callEffect i.name i.types != .safe then return true
    -- A receiver can add bounds not present on the method. Even a
    -- policy-safe implementation must check those on its concrete inputs.
    let .forward w := methods.choice i ProcedureBindings.receiverTarget? | return false
    return procs[w.name]?.any (!·.decl.bounds.isEmpty)
  let .ok target := program.selectMethod app | return .conditional
  let safeDefault := fun name => (issue name).isNone && (calls name).toOption.any fun sites =>
    sites.all fun (n,ts) => !needed ⟨n,ts⟩
  match CallPolicy.firstDispatch? methods target {
      params, calls, needed, issue, safeDefault
      -- A local issue depends on the declaration. Its selected calls
      -- are the only type-dependent observations in this query.
      bodyInputs := fun _ _ => []
      requireBinding := true
      select := fun i => (program.selectMethod i).map some } with
  | .ok none => return .safe
  | .ok (some _) => return .excluded
  | .error _ => return .conditional

end Vive.Core
