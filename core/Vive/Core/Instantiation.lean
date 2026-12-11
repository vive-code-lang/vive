import Vive.Core.Instantiation.Callees
import Vive.Core.TypeBindings
import Vive.Core.TypeGrowth
import Vive.Analysis.Reachable.Fold

/-! Visit reachable concrete procedure instances and reject unbounded specialization. -/
namespace Vive.Core

abbrev ProcInstance.reachableFromRoots := @Analysis.Reachable.reachableFromRoots ProcInstance _ _ _

def ProcInstance.reachableFrom (root : ProcInstance) (callees : ProcInstance → Result (List ProcInstance)) :=
  ProcInstance.reachableFromRoots [root] callees

/-- Specialization and optimization visit the same concrete call instances.
    Each traversal indexes its own checked revision once. -/
def Checked.instancesFrom (p : Checked) (roots : List ProcInstance) : Result (List ProcInstance) :=
  let byName := p.proceduresByName
  ProcInstance.reachableFromRoots roots (p.indexedCallees byName)

def Checked.reachableInstances (p : Checked) (entry : String) : Result (List ProcInstance) :=
  p.instancesFrom [⟨entry,[]⟩]

/-- Reuse the traversal's first-match index for optional and required lookups. -/
structure InstanceReader where
  find? : String → Option CheckedProc
  procedure : String → Result CheckedProc
  instancesFrom : List ProcInstance → Result (List ProcInstance)

abbrev Checked.instanceReader (p : Checked) : InstanceReader :=
  ⟨p.findProc?, p.procedure, p.instancesFrom⟩

@[inline] private def indexedReader (p : Checked) : InstanceReader :=
  let index := p.proceduresByName
  let find := fun name => index[name]?
  { find? := find
    procedure := fun name => (find name).elim (.error s!"unknown procedure '{name}'") .ok
    instancesFrom := fun roots => ProcInstance.reachableFromRoots roots (p.indexedCallees index) }

@[csimp] private theorem instanceReader_eq : Checked.instanceReader = indexedReader := by
  funext p
  simp only [Checked.instanceReader,indexedReader,Checked.proceduresByName_eq]
  rfl

/-- On refusal, visit calls in the same PC order as `callSites`. Successful
    instantiations need only the cached requests. -/
def Checked.methodError (p : Checked) (q : CheckedProc) (types : List Ty) (why : String) : String :=
  let pc := q.callPC? types fun request => !(p.selectMethod request).isOk
  let row := pc.bind (q.decl.body[·]?)
  let location := (row.map (·.location)).getD q.decl.location
  let caller := ProcInstance.mk q.decl.sourceName types
  s!"{location}: {why} in '{caller.spelling}'"

/-- The selected direct callees of one concrete method instance. -/
def Checked.methodCallees (p : Checked) (inst : ProcInstance) (find := p.findProc?) : Result (List ProcInstance) := do
  let some d := find inst.name | throw s!"unknown procedure '{inst.name}'"
  let callees ← d.calleesAt inst.types
  (p.selectCallees callees).mapError (p.methodError d inst.types)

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
  let reader := p.instanceReader
  ProcInstance.reachableFromRoots roots (fun inst => p.methodCallees inst reader.find?)

/-- Parameter constraints from direct and late-bound call sites, in diagnostic order. -/
def Checked.nativeEdges (p : Checked) : Result (List TypeGrowth.Edge) := do
  let reader := p.instanceReader
  let receivers := p.methods.filter fun (_, row) => !row.receivers.isEmpty || !row.families.isEmpty
  let mut edges := []
  for caller in p.procs do
    for (name, types) in ← caller.callSites do
      let callee ← reader.procedure name
      edges := TypeGrowth.add edges caller.decl.name name callee.decl.params types
      if let some row := receivers.lookup name then
        if let some source := types.head? then
          unless (row.targets.lookup types).isSome do
            for (name,family) in row.families do
              let args := match source with
                | .named n args => if n == name then args else []
                | .var _ => List.replicate family.params.length source
                | _ => []
              let impl ← reader.procedure family.target
              edges := TypeGrowth.add edges caller.decl.name family.target impl.decl.params args
            for (policy, target) in row.receivers do
              if let some fixed := source.receiverBindings? policy then
                let impl ← reader.procedure target
                edges := TypeGrowth.add edges caller.decl.name target impl.decl.params (types.tail.map (·.subst fixed))
  return edges

def finiteNativeInstantiations (p : Checked) : Result Unit := do
  TypeGrowth.check (← p.nativeEdges)

end Vive.Core
