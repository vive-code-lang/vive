import Vive.Core.Instantiation.Diagnostic
import Vive.Core.Instantiation.Reader
import Vive.Core.TypeGrowth.Calls

/-! Admit concrete method calls and reject unbounded specialization. -/
namespace Vive.Core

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

end Vive.Core
