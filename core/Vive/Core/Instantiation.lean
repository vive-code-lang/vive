import Vive.Core.Instantiation.Callees
import Vive.Core.TypeBindings
import Vive.Core.TypeGrowth
import Vive.Analysis.Reachable

/-! Visit reachable concrete procedure instances and reject unbounded specialization. -/
namespace Vive.Core

namespace ProcInstance

abbrev Scan := @Analysis.Reachable.Scan ProcInstance _
abbrev reachableFromRoots := @Analysis.Reachable.reachableFromRoots ProcInstance _ _ _
abbrev reachableFromRoots_scan := @Analysis.Reachable.reachableFromRoots_scan ProcInstance _ _ _

end ProcInstance

def ProcInstance.reachableFrom (root : ProcInstance) (callees : ProcInstance → Result (List ProcInstance)) :=
  ProcInstance.reachableFromRoots [root] callees

/-- Specialization and optimization visit the same concrete call instances.
    Each traversal indexes its own checked revision once. -/
def Checked.instancesFrom (p : Checked) (roots : List ProcInstance) : Result (List ProcInstance) :=
  let byName := p.proceduresByName
  ProcInstance.reachableFromRoots roots (p.indexedCallees byName)

def Checked.reachableInstances (p : Checked) (entry : String) : Result (List ProcInstance) :=
  p.instancesFrom [⟨entry,[]⟩]

/-- Keep first-match semantics in the traversal and build one table per
    compiled visit, shared across every requested procedure name. -/
private def withProcedures (p : Checked) (visit : (String → Option CheckedProc) → α) : α :=
  visit p.findProc?

@[inline] private def withIndex (p : Checked) (visit : (String → Option CheckedProc) → α) : α :=
  let index := p.proceduresByName
  visit fun name => index[name]?

@[csimp] private theorem withProcedures_eq : @withProcedures = @withIndex := by
  funext α p visit
  unfold withProcedures withIndex
  apply congrArg visit
  funext name
  exact (p.proceduresByName_eq name).symm

/-- The selected direct callees of one concrete method instance. -/
def Checked.methodCallees (p : Checked) (inst : ProcInstance) (find := p.findProc?) : Result (List ProcInstance) := do
  let some d := find inst.name | throw s!"unknown procedure '{inst.name}'"
  let callees ← d.calleesAt inst.types
  (p.selectCallees callees).mapError fun msg => s!"{d.decl.location}: {msg}"

/-- An abstract readonly parameter can become scalar at a concrete instance. -/
def Checked.needsLogicalInstances (p : Checked) : Bool :=
  let captured := p.procs.any (·.decl.callbackLoans)
  p.procs.any fun q =>
    (captured && !q.decl.params.isEmpty) ||
      let args := q.decl.args.toArray
      q.decl.requiredReadOnly.any fun i => (args[i]?).any fun s => s.ty matches .var _

/-- Generic methods can remain abstract in a library. Every ordinary concrete
    caller must have implementations for its reachable concrete instances. Logical
    scalar obligations also visit ordinary generic instances without methods. -/
def Checked.methodInstances (p : Checked) (visitOrdinary := p.needsLogicalInstances) : Result (List ProcInstance) := do
  if p.methods.isEmpty && !visitOrdinary then return []
  let roots := p.procs.filterMap fun q =>
    if q.decl.params.isEmpty then some (ProcInstance.mk q.decl.name []) else none
  withProcedures p fun find => ProcInstance.reachableFromRoots roots (fun inst => p.methodCallees inst find)

/-- Parameter constraints from direct and late-bound call sites, in diagnostic order. -/
def Checked.nativeEdges (p : Checked) : Result (List TypeGrowth.Edge) := withProcedures p fun find => do
  let procedure name := (find name).elim (.error s!"unknown procedure '{name}'") Except.ok
  let receivers := p.methods.filter fun (_, row) => !row.receivers.isEmpty || !row.families.isEmpty
  let mut edges := []
  for caller in p.procs do
    for (name, types) in ← caller.callSites do
      let callee ← procedure name
      edges := TypeGrowth.add edges caller.decl.name name callee.decl.params types
      if let some row := receivers.lookup name then
        if let some source := types.head? then
          unless (row.targets.lookup types).isSome do
            for (name,family) in row.families do
              let args := match source with
                | .named n args => if n == name then args else []
                | .var _ => List.replicate family.params.length source
                | _ => []
              let impl ← procedure family.target
              edges := TypeGrowth.add edges caller.decl.name family.target impl.decl.params args
            for (policy, target) in row.receivers do
              if let some fixed := source.receiverBindings? policy then
                let impl ← procedure target
                edges := TypeGrowth.add edges caller.decl.name target impl.decl.params (types.tail.map (·.subst fixed))
  return edges

def finiteNativeInstantiations (p : Checked) : Result Unit := do
  TypeGrowth.check (← p.nativeEdges)

end Vive.Core
