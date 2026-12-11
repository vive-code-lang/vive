-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Analysis.NameIndex
import Vive.Identifier.Fresh
import Vive.Core.SSA.Build
import Vive.Core.Instantiation.Selection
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

/-- An issued alias already carries the concrete types in its slots. -/
def Aliases.rename (named : Aliases) (inst : ProcInstance) : ProcInstance :=
  (named.lookup inst).elim inst fun name => ⟨name,[]⟩

def callTarget (methods : MethodTable) (named : Aliases) (inst : ProcInstance) (symbolic : Bool) : ProcInstance :=
  match methods.lookup inst.name with
  | none => named.rename inst
  | some b =>
    let receiver := if symbolic then ProcedureBindings.fixedReceiver? else ProcedureBindings.receiverTarget?
    match b.choose inst.types receiver with
    | .exact target => ⟨target,[]⟩
    | .forward target => named.rename target
    | .original | .missing => named.rename inst

def calls (methods : MethodTable) (named : Aliases) (bindings : List (String × Ty))
    (ins : Instr) (symbolic := false) : Instr := match ins with
  | .step (.call callee types args windows) yes no =>
    let target := callTarget methods named ⟨callee,actualTypes bindings types⟩ symbolic
    .step (.call target.name target.types args windows) yes no
  | ins => ins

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
    let target := dispatch.names.rename ((dispatch.methods.select actual).toOption.getD actual)
    (target.name,target.types)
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
  let concrete := instances.map dispatch.names.rename
  return ({p with procs := original ++ procs}, concrete, sources ++ origins)

end Vive.Core.AdmissionInstances
