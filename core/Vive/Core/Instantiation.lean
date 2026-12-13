import Vive.Core.Instantiation.Diagnostic
import Vive.Core.Instantiation.Reader
import Vive.Core.TypeGrowth.Calls
import Vive.Core.ScalarInputs.Forwarding

/-! Admit concrete method calls and reject unbounded specialization. -/
namespace Vive.Core

/-- The selected direct callees of one concrete method instance. -/
def Checked.methodCallees (p : Checked) (inst : ProcInstance) (find := p.findProc?)
    (select := p.selectCallees) : Result (List ProcInstance) := do
  let some d := find inst.name | throw s!"unknown procedure '{inst.name}'"
  let callees ← d.calleesAt inst.types
  (select callees).mapError (p.methodError d inst.types)

/-- Generic calls can forward loans. For scalar inputs, the concrete
    instance also determines whether a read or the original of a private
    copy is preserved. -/
def Checked.needsLogicalInstances (p : Checked) : Bool :=
  let captured := p.procs.any (·.decl.callbackLoans)
  -- Numeric templates can prove reads through the original call graph.
  -- Shared actuals and storage can acquire new obligations at an instance.
  let scalarGraph := deferredIndex fun _ => p.procs.all fun q =>
    q.decl.params.isEmpty || (q.decl.slots.all (fun s => ScalarInputs.scalarType q.decl s.ty) &&
      q.code.all fun ins => match ins with
        | .step (.call _ _ args _) .. => allDistinct args
        | _ => true)
  let reader := ScalarInputs.Forwarding.indexed p
  p.procs.any fun q =>
    !q.decl.params.isEmpty && (captured || !q.decl.valueInputs.isEmpty ||
      let args := q.decl.args.toArray
      q.decl.requiredReadOnly.any fun i => (args[i]?).any fun s =>
        (s.ty matches .var _) && (!scalarGraph.get || !ScalarInputs.preserves p q i reader))

/-- Generic methods can remain abstract in a library. Every ordinary concrete
    caller must have implementations for its reachable concrete instances. Logical
    scalar obligations also visit ordinary generic instances without methods. -/
@[inline] def Checked.methodInstances (p : Checked) (visitOrdinary := p.needsLogicalInstances) : Result (List ProcInstance) := do
  if p.methods.isEmpty && !visitOrdinary then return []
  let roots := p.procs.filterMap fun q =>
    if q.decl.params.isEmpty then some (ProcInstance.mk q.decl.name []) else none
  let reader := p.instanceReader
  let methods := p.methodReader roots.length
  ProcInstance.reachableFromRoots roots (fun inst => p.methodCallees inst reader.find? methods.select)

/-- A receiver implementation can contribute a growing arc. Match the
    same candidate calls used for admission. -/
private def growthError (p : Checked) (e : TypeGrowth.Edge) : String := Id.run do
  let some caller := p.findProc? e.src.1 | return TypeGrowth.why e
  let some callee := p.findProc? e.dst.1 | return TypeGrowth.why e
  let contributes := fun (call : TypeGrowth.Call) =>
    call.1 == e.dst.1 && (TypeGrowth.add [] e.src.1 call.1 callee.decl.params call.2).contains e
  let pc := caller.firstCall? [] fun req pc =>
    if (TypeGrowth.recipes p (req.name,req.types)).any contributes then some pc else none
  let source := {e with src := (caller.decl.sourceName,e.src.2), dst := (callee.decl.sourceName,e.dst.2)}
  return s!"{caller.callLocation pc}: {TypeGrowth.why source}"

/-- Inlining lets admission share the procedure index with `methodInstances`. -/
@[inline] def finiteNativeInstantiations (p : Checked) : Result Unit := do
  TypeGrowth.check (← p.nativeEdges) (growthError p)

end Vive.Core
