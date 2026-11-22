-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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


private noncomputable def longest : List String → Nat
  | [] => 0
  | name :: names => max name.length (longest names)

private theorem member_length (member : value ∈ names) : value.length ≤ longest names := by
  induction names with
  | nil => simp at member
  | cons name names ih =>
    rcases List.mem_cons.mp member with same | tail
    · subst value
      exact Nat.le_max_left ..
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

/-- Follow the existing printed-name convention until the symbol is unused. The
    maximum length of the finite occupied set occurs only in the termination proof. -/
def freshName (used : Std.HashSet String) (name : String) : String :=
  if _occupied : used.contains name then freshName used (name ++ "'") else name
termination_by longest used.toList + 1 - name.length
decreasing_by
  have bound := member_length (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr _occupied))
  rw [String.length_append]
  have one : "'".length = 1 := rfl
  omega

theorem freshName_unused (used : Std.HashSet String) (name : String) :
    freshName used name ∉ used := by
  fun_induction freshName used name with
  | case1 current occupied ih =>
    rw [freshName,dif_pos occupied]
    exact ih
  | case2 current free =>
    rw [freshName,dif_neg free]
    exact fun present => free (Std.HashSet.mem_iff_contains.mp present)

def nameInstances (p : Checked) (instances : List ProcInstance) : Names := Id.run do
  let mut used := p.procs.foldl (init := ({} : Std.HashSet String)) fun names proc => names.insert proc.decl.name
  let mut named := []
  for inst in instances do
    unless inst.types.isEmpty do
      let base := s!"{inst.name}<{String.intercalate "," (inst.types.map Ty.spelling)}>"
      let name := freshName used base
      used := used.insert name
      named := (inst, name) :: named
  return named.reverse

def actualTypes (bindings : List (String × Ty)) (types : List Ty) :=
  if bindings.isEmpty then types else types.map (·.subst bindings)

def calls (methods : MethodTable) (named : Names) (bindings : List (String × Ty))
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
  names : Names
  signatures : SSA.Signatures

/-- All bodies in the safety graph see the same checked declarations, including
    callbacks from other packages. Each instance has its concrete formal types. -/
def dispatchFor (p : Checked) (named : Names) : Dispatch := Id.run do
  let source := p.proceduresByName
  let mut sigs := SSA.signatures (p.procs.map (·.decl))
  for (inst, symbol) in named do
    if let some q := source[inst.name]? then
      let bindings := q.decl.params.zip inst.types
      sigs := sigs.insert symbol (SSA.signature q.decl (·.subst bindings))
  return ⟨p.methods, named, sigs⟩

def bindCalls (dispatch : Dispatch) (bindings : List (String × Ty)) (p : CheckedProc) : CheckedProc :=
  let code := p.code.map fun ins => calls dispatch.methods dispatch.names bindings ins (!p.decl.params.isEmpty)
  {p with graph := SSA.build p.decl code dispatch.signatures}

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

/-- Source and checked bodies stay in the same order when the additional views are issued. -/
def view (dispatch : Dispatch) (bodies : List (CheckedProc × Proc))
    (row : ProcInstance × String) : Result (CheckedProc × Proc) := do
  let (inst,symbol) := row
  let some (proc,source) := bodies.find? (fun pair => pair.1.decl.name == inst.name)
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
  let additional ← named.mapM (view dispatch (p.procs.zip sources))
  let original := p.procs.map (bindCalls dispatch [])
  let (procs, origins) := additional.unzip
  let concrete := instances.map fun inst => (named.lookup inst).elim inst fun name => ⟨name, []⟩
  return ({p with procs := original ++ procs}, concrete, sources ++ origins)

end Vive.Core.AdmissionInstances
