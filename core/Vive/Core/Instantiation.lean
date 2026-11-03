import Vive.Core.Instantiation.Callees
import Vive.Core.TypeGrowth

/-! Visit reachable concrete procedure instances and reject unbounded specialization. -/
namespace Vive.Core

namespace ProcInstance

/-- Finite successful executions of the instance worklist, including its returned order. -/
inductive Scan (callees : ProcInstance → Result (List ProcInstance)) :
    List ProcInstance → List ProcInstance → List ProcInstance → Prop where
  | finish : Scan callees [] seen seen.reverse
  | skip (known : seen.contains current = true) (rest : Scan callees pending seen found) :
      Scan callees (current :: pending) seen found
  | visit (fresh : seen.contains current = false) (called : callees current = .ok children)
      (rest : Scan callees (children ++ pending) (current :: seen) found) :
      Scan callees (current :: pending) seen found

private abbrev Scanned (callees : ProcInstance → Result (List ProcInstance))
    (pending seen : List ProcInstance) :=
  { out : Result (List ProcInstance) // ∀ found, out = .ok found → Scan callees pending seen found }

private instance : Inhabited (Scanned callees pending seen) :=
  ⟨⟨.error "",fun _ bad => by cases bad⟩⟩

private partial def visit (callees : ProcInstance → Result (List ProcInstance))
    (pending seen : List ProcInstance) : Scanned callees pending seen :=
  match pending with
  | [] => ⟨.ok seen.reverse,fun _ hit => by cases hit; exact .finish⟩
  | current :: pending =>
    if known : seen.contains current then
      let tail := visit callees pending seen
      ⟨tail.val,fun found hit => .skip known (tail.property found hit)⟩
    else
      match called : callees current with
      | .error message => ⟨.error message,fun _ bad => by cases bad⟩
      | .ok children =>
        let tail := visit callees (children ++ pending) (current :: seen)
        ⟨tail.val,fun found hit => .visit (Bool.eq_false_iff.mpr known) called (tail.property found hit)⟩

/-- Visit each concrete procedure once, following callees in the order supplied. -/
def reachableFromRoots (roots : List ProcInstance) (callees : ProcInstance → Result (List ProcInstance)) :
    Result (List ProcInstance) :=
  (visit callees roots []).val

theorem reachableFromRoots_scan (returned : reachableFromRoots roots callees = .ok found) :
    Scan callees roots [] found := (visit callees roots []).property found returned

end ProcInstance

def ProcInstance.reachableFrom (root : ProcInstance) (callees : ProcInstance → Result (List ProcInstance)) :=
  ProcInstance.reachableFromRoots [root] callees

/-- Specialization and optimization visit the same concrete call instances.
    Each traversal indexes its own checked revision once. -/
def Checked.reachableInstances (p : Checked) (entry : String) : Result (List ProcInstance) :=
  let byName := p.proceduresByName
  (ProcInstance.mk entry []).reachableFrom fun inst => do
    let some proc := byName[inst.name]? | throw s!"unknown procedure '{inst.name}'"
    p.selectCallees (← proc.calleesAt inst.types)

/-- The selected direct callees of one concrete method instance. -/
def Checked.methodCallees (p : Checked) (inst : ProcInstance) : Result (List ProcInstance) := do
  let some d := p.findProc? inst.name | throw s!"unknown procedure '{inst.name}'"
  let callees ← d.calleesAt inst.types
  (p.selectCallees callees).mapError fun msg => s!"{d.decl.location}: {msg}"

/-- Generic methods can remain abstract in a library. Every ordinary concrete
    caller must have implementations for its reachable concrete instances. -/
def Checked.methodInstances (p : Checked) : Result (List ProcInstance) := do
  if p.methods.isEmpty then return []
  let roots := p.procs.filterMap fun q =>
    if q.decl.params.isEmpty then some (ProcInstance.mk q.decl.name []) else none
  ProcInstance.reachableFromRoots roots p.methodCallees

def finiteNativeInstantiations (p : Checked) : Result Unit := do
  let mut edges := []
  for caller in p.procs do
    for (name, types) in ← caller.callSites do
      let callee ← p.procedure name
      edges := TypeGrowth.add edges caller.decl.name name callee.decl.params types
  TypeGrowth.check edges

end Vive.Core
