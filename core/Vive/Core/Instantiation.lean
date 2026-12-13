import Vive.Core.Instantiation.Diagnostic
import Vive.Core.Instantiation.Reader
import Vive.Core.TypeGrowth.Calls
import Vive.Core.ScalarInputs

/-! Admit concrete method calls and reject unbounded specialization. -/
namespace Vive.Core

/-- The selected direct callees of one concrete method instance. -/
def Checked.methodCallees (p : Checked) (inst : ProcInstance) (find := p.findProc?)
    (select := p.selectCallees) : Result (List ProcInstance) := do
  let some d := find inst.name | throw s!"unknown procedure '{inst.name}'"
  let callees ← d.calleesAt inst.types
  (select callees).mapError (p.methodError d inst.types)

/-- Defaults and nominal implementations can introduce obligations at the selected type instance. -/
def MethodTable.preparesInstances (methods : MethodTable) : Bool :=
  methods.any fun (_, b) => b.hasDefault || !b.receivers.isEmpty || !b.families.isEmpty

/-- An editable type parameter can become a scalar. A method's selected
    implementation can preserve more inputs than its signature promises. -/
private def abstractInput (d : Proc) (s : Slot) :=
  s.live && (if s.ty matches .var _ then d.isMethod || !ScalarInputs.scalarType d s.ty
             else d.isMethod && s.ty.isScalar)

/-- A nongeneric caller starts instance admission. Helpers and foreign
    callbacks can forward its type arguments to other procedures. -/
private def calledGenerics (p : Checked) : Std.HashSet String := Id.run do
  let mut hasRoot := false
  let mut names := {}
  for q in p.procs do
    for (name,ts) in q.callSites.toOption.getD [] do
      unless ts.isEmpty do
        hasRoot := hasRoot || q.decl.params.isEmpty
        names := names.insert name
  return if hasRoot then names else {}

/-- Ask the same permission reader as admission. Its forwarding check
    includes private helpers between the requested read and a generic. -/
private def unresolvedRead (p : Checked) :=
  let reader : ScalarInputs.Reader p := {}
  p.procs.any fun q =>
    let slots := deferredIndex fun _ => (ValueInputs.bodyScope q.decl).slots.toArray
    -- The earliest declared read or local is the first argument that
    -- might need preservation without a repeated actual.
    let first := q.decl.requiredReadOnly.foldl min q.decl.args.length
    (ScalarInputs.candidateCalls q q.decl.slotCount first).any fun (_,site,args) =>
      let declared := args.zipIdx.filter fun x => q.decl.requiredReadOnly.contains x.1
      let actuals := ScalarInputs.candidateArguments slots.get q.decl.args.length args
      let demands := declared ++ actuals
      !demands.isEmpty && (reader.context.val.find? site.name).any fun target =>
        reader.withInputs target fun allowed =>
          demands.any fun (slot,i) => slots.get[slot]!.ty.isScalar && !allowed i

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
  let declared := p.procs.any fun q =>
    !q.decl.params.isEmpty && (captured || !q.decl.valueInputs.isEmpty ||
      let args := q.decl.args.toArray
      q.decl.requiredReadOnly.any fun i => (args[i]?).any fun s =>
        (s.ty matches .var _) && (!scalarGraph.get || !ScalarInputs.preserves p q i reader))
  declared ||
  -- Defaults and nominal methods already request the full traversal.
  let calls := deferredIndex fun _ => if p.methods.preparesInstances then {} else calledGenerics p
  let unresolved := deferredIndex fun _ => unresolvedRead p
  p.procs.any fun q => !q.decl.params.isEmpty && q.decl.args.any (abstractInput q.decl) &&
    calls.get.contains q.decl.name && unresolved.get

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
