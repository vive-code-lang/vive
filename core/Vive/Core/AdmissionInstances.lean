-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Analysis.NameIndex
import Vive.Identifier.Fresh
import Vive.Core.SSA.Build
import Vive.Core.Instantiation.Callees
import Vive.Core.TypeBindings

/-! The source checker normally propagates a generic body's resource, worker
    and scalar-input requirements to its callers. With an exact binding, an
    invocation forwarded through another generic can have different duties.
    Give each reachable instantiation its own name in the admission graph.
    The original abstract bodies still check every open call in a library. -/
namespace Vive.Core.AdmissionInstances

private abbrev Names := List (ProcInstance × String)
abbrev Aliases := Analysis.Associations ProcInstance String

def freshName (used : Std.HashSet String) (name : String) : String :=
  Identifier.fresh used.inner '\'' name

theorem freshName_unused (used : Std.HashSet String) (name : String) :
    freshName used name ∉ used :=
  Identifier.fresh_unused used.inner '\'' name

def nameInstances (p : Checked) (instances : List ProcInstance) : Names := Id.run do
  let mut used := p.procs.foldl (init := ({} : Std.HashSet String)) fun names proc => names.insert proc.decl.name
  let mut named := []
  for inst in instances do
    unless inst.types.isEmpty do
      let name := freshName used inst.spelling
      used := used.insert name
      named := (inst, name) :: named
  return named.reverse

def actualTypes (bindings : List (String × Ty)) (types : List Ty) :=
  if bindings.isEmpty then types else types.map (·.subst bindings)

def calls (methods : MethodTable) (named : Aliases) (bindings : List (String × Ty))
    (ins : Instr) (symbolic := false) : Instr := match ins with
  | .step (.call callee types args windows) yes no =>
    let types := actualTypes bindings types
    if let some target := methods.target? callee types then
      .step (.call target [] args windows) yes no
    else
      let receiver := (methods.lookup callee).bind fun b =>
        if symbolic then b.fixedReceiver? types else b.receiverTarget? types
      let selected : ProcInstance := match receiver with
        | some impl => ⟨impl, types.tail⟩
        | none =>
          match (methods.lookup callee).bind (·.familyTarget? types) with
          | some (impl,arguments) => ⟨impl,arguments⟩
          | none => ⟨callee,types⟩
      match named.lookup selected with
      | some name => .step (.call name [] args windows) yes no
      | none => .step (.call selected.name selected.types args windows) yes no
  | ins => ins

/-- The safety graph follows the same selected body as concrete instantiation
    and preserves all argument places, borrow windows and both continuations. -/
theorem exact_call (row : methods.lookup callee = some implementations)
    (hit : implementations.targets.lookup (actualTypes bindings types) = some target) :
    MethodTable.select methods ⟨callee, actualTypes bindings types⟩ = .ok ⟨target, []⟩ ∧
    calls methods named bindings (.step (.call callee types args windows) yes no) =
      .step (.call target [] args windows) yes no := by
  simp [MethodTable.select, calls, MethodTable.target?, row, hit, Option.orElse, pure] <;> rfl

/-- A missing tuple keeps the original generic body for execution and points
    admission at that very instance's local name. -/
theorem default_call (row : methods.lookup callee = some implementations)
    (defaultBody : implementations.hasDefault = true)
    (miss : implementations.targets.lookup (actualTypes bindings types) = none)
    (instanceName : named.lookup ⟨callee, actualTypes bindings types⟩ = some target) :
    MethodTable.select methods ⟨callee, actualTypes bindings types⟩ =
        .ok ⟨callee, actualTypes bindings types⟩ ∧
    calls methods named bindings (.step (.call callee types args windows) yes no) =
      .step (.call target [] args windows) yes no := by
  simp [MethodTable.select, calls, MethodTable.target?, ProcedureBindings.receiverTarget?, ProcedureBindings.familyTarget?, row,
    miss, defaultBody, instanceName, pure] <;> rfl

/-- A receiver implementation forwards the caller's remaining types to the same body in both graphs. -/
theorem receiver_call (row : methods.lookup callee = some implementations)
    (miss : implementations.targets.lookup (actualTypes bindings types) = none)
    (hit : implementations.receiverTarget? (actualTypes bindings types) = some target)
    (visit : named.lookup ⟨target, (actualTypes bindings types).tail⟩ = some selected) :
    MethodTable.select methods ⟨callee, actualTypes bindings types⟩ =
      .ok ⟨target, (actualTypes bindings types).tail⟩ ∧
    calls methods named bindings (.step (.call callee types args windows) yes no) =
      .step (.call selected [] args windows) yes no := by
  simp [MethodTable.select, calls, MethodTable.target?, row, miss, hit, visit, pure] <;> rfl

structure Dispatch where
  methods : MethodTable
  names : Aliases
  signatures : SSA.Signatures

/-- All bodies in the safety graph see the same checked declarations, including
    callbacks from other packages. Each instance has its concrete formal types.
    Keep the alias index outside the loop that renames visited instances. -/
@[noinline] def dispatchFor (p : Checked) (named : Names) : Dispatch := Id.run do
  let source := p.proceduresByName
  let mut sigs := SSA.signatures (p.procs.map (·.decl))
  for (inst, symbol) in named do
    if let some q := source[inst.name]? then
      let bindings := q.decl.params.zip inst.types
      sigs := sigs.insert symbol (SSA.signature q.decl (·.subst bindings))
  return ⟨p.methods, .ofList named, sigs⟩

def Dispatch.unchanged (d : Dispatch) (previous : SSA.Signatures) : Instr → Bool
  | .step (.call name types ..) .. =>
      (d.methods.lookup name).isNone && (d.names.lookup ⟨name,types⟩).isNone &&
        decide (previous[name]? = d.signatures[name]?)
  | _ => true

/-- Concrete instantiations need new homes. An original body can keep its
    checked graph if every call retains its target and frame effects. -/
def bindCalls (dispatch : Dispatch) (bindings : List (String × Ty)) (p : CheckedProc) : CheckedProc :=
  let graph := if bindings.isEmpty && p.code.all (dispatch.unchanged p.graph.calls) then
    p.graph.withCalls dispatch.signatures
  else
    let code := p.code.map fun ins => calls dispatch.methods dispatch.names bindings ins (!p.decl.params.isEmpty)
    SSA.build p.decl code dispatch.signatures
  {p with graph}

/-- The exact slots, unwind masks and instructions checked for a named generic instance. -/
def instantiate (dispatch : Dispatch) (proc : CheckedProc)
    (inst : ProcInstance) (symbol : String) : CheckedProc :=
  let d := proc.decl
  let bindings := d.params.zip inst.types
  let concrete := fun (slot : Slot) => {slot with ty := slot.ty.subst bindings}
  let callback := d.callback.map fun (name,types) =>
    let actual := ProcInstance.ofCall name types bindings
    let selected := (dispatch.methods.select actual).toOption.getD actual
    match dispatch.names.lookup selected with
    | some n => (n,[])
    | none => (selected.name,selected.types)
  let decl := {d with
    name := symbol, callback, params := [], keyParams := [], orderParams := []
    args := d.args.map concrete, locals := d.locals.map concrete}
  let implicitForgets := proc.implicitForgets.map fun (pc, ty) => (pc, ty.subst bindings)
  bindCalls dispatch bindings {proc with decl, implicitForgets}

/-- Keep each generic body paired with its original declaration. -/
abbrev bodyIndex (p : Checked) (sources : List Proc) :=
  Analysis.NameIndex.first (·.1.decl.name) (p.procs.zip sources)

def view (dispatch : Dispatch) (bodies : Analysis.NameIndex (Option (CheckedProc × Proc)))
    (row : ProcInstance × String) : Result (CheckedProc × Proc) := do
  let (inst,symbol) := row
  let some (proc,source) := bodies.get inst.name
    | throw s!"unknown procedure '{inst.name}'"
  return (instantiate dispatch proc inst symbol,source)

/-- Only the three interprocedural safety checks consume these views. Slots,
    source locations, control flow and unwind masks come from the checked body.
    Execution and native lowering continue to use the original program. -/
def prepare (p : Checked) (instances : List ProcInstance) (sources : List Proc) :
    Result (Checked × List ProcInstance × List Proc) := do
  let named := nameInstances p instances
  if named.isEmpty then return (p, instances, sources)
  let dispatch := dispatchFor p named
  let bodies := bodyIndex p sources
  let additional ← named.mapM (view dispatch bodies)
  let original := p.procs.map (bindCalls dispatch [])
  let (procs, origins) := additional.unzip
  let concrete := instances.map fun inst => (dispatch.names.lookup inst).elim inst fun name => ⟨name, []⟩
  return ({p with procs := original ++ procs}, concrete, sources ++ origins)

end Vive.Core.AdmissionInstances
