-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Identifier.Fresh
import Vive.Core.SSA.Build
import Vive.Core.Instantiation.Names
import Vive.Core.TypeBindings

/-! The source checker normally propagates a generic body's resource, worker
    and scalar-input requirements to its callers. With an exact binding, an
    invocation forwarded through another generic can have different duties.
    Give each reachable instantiation its own name in the admission graph.
    The original abstract bodies still check every open call in a library. -/
namespace Vive.Core.AdmissionInstances

private abbrev Names := List (ProcInstance × String)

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
      let base := s!"{inst.name}<{String.intercalate "," (inst.types.map Ty.spelling)}>"
      let name := freshName used base
      used := used.insert name
      named := (inst, name) :: named
  return named.reverse

def actualTypes (bindings : List (String × Ty)) (types : List Ty) :=
  if bindings.isEmpty then types else types.map (·.subst bindings)

def calls (methods : MethodTable) (named : InstanceNames) (bindings : List (String × Ty))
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
  names : InstanceNames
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
  return ⟨p.methods, .build named, sigs⟩

private def unchanged (d : Dispatch) (previous : SSA.Signatures) : Instr → Bool
  | .step (.call name types ..) .. =>
      (d.methods.lookup name).isNone && (d.names.lookup ⟨name,types⟩).isNone &&
        decide (previous[name]? = d.signatures[name]?)
  | _ => true

private theorem unchanged_call (h : unchanged d previous ins) :
    calls d.methods d.names [] ins symbolic = ins := by
  cases ins <;> try rfl
  rename_i op y z
  cases op <;> try rfl
  simp only [unchanged,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
  simp [calls,actualTypes,MethodTable.target?,h.1.1,h.1.2]

/-- Concrete instantiations need new homes. An original body can keep its
    checked graph if every call retains its target and frame effects. -/
def bindCalls (dispatch : Dispatch) (bindings : List (String × Ty)) (p : CheckedProc) : CheckedProc :=
  let graph := if bindings.isEmpty && p.code.all (unchanged dispatch p.graph.calls) then
    p.graph.withCalls dispatch.signatures
  else
    let code := p.code.map fun ins => calls dispatch.methods dispatch.names bindings ins (!p.decl.params.isEmpty)
    SSA.build p.decl code dispatch.signatures
  {p with graph}

private theorem instruction_id (ins : Instr) : (ReadMap.mk id id).instruction ins = ins := by
  have slot : (ReadMap.mk id id).operand = fun _ => id := by funext r i; cases r <;> rfl
  have arg : (ReadMap.mk id id).argument = id := by funext a; cases a <;> rfl
  cases ins <;> simp [ReadMap.instruction,ReadMap.operation,slot,arg,Operation.mapOperands_identity]

theorem bindCalls_typed_reads (d : Dispatch) (bs) (p : CheckedProc) (pc : Nat) :
    ∃ r : ReadMap, r.Typed p.decl.slots.toArray ∧ (bindCalls d bs p).code[pc]? =
      (p.code.map fun ins => calls d.methods d.names bs ins (!p.decl.params.isEmpty))[pc]?.map r.instruction := by
  unfold bindCalls
  split
  · rename_i h
    obtain ⟨empty,keep⟩ := Bool.and_eq_true_iff.mp h
    have : bs = [] := List.isEmpty_iff.mp empty
    subst bs
    refine ⟨⟨id,id⟩,ReadMap.Typed.identity _,?_⟩
    change p.code[pc]? = _
    rw [Array.getElem?_map]
    by_cases inRange : pc < p.code.size
    · simp [inRange,unchanged_call (Array.all_eq_true.mp keep pc inRange),instruction_id]
    · rw [getElem?_neg p.code pc inRange]; rfl
  · exact SSA.build_typed_reads _ _ _ _ pc

theorem bindCalls_reads (d : Dispatch) (bs) (p : CheckedProc) (hit : p.code[(pc : Nat)]? = some ins) :
    ∃ r : ReadMap, r.Typed p.decl.slots.toArray ∧ (bindCalls d bs p).code[pc]? =
      some (r.instruction (calls d.methods d.names bs ins (!p.decl.params.isEmpty))) := by
  obtain ⟨r,ty,read_⟩ := bindCalls_typed_reads d bs p pc
  rw [Array.getElem?_map,hit] at read_
  exact ⟨r,ty,read_⟩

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

/-- Index the checked procedure together with its source annotation. -/
abbrev sourceIndex (procs : List CheckedProc) (sources : List Proc) :=
  Analysis.NameIndex.first (fun row : CheckedProc × Proc => row.1.decl.name) (procs.zip sources)

def view (dispatch : Dispatch) (bodies : Analysis.NameIndex (Option (CheckedProc × Proc)))
    (row : ProcInstance × String) : Result (CheckedProc × Proc) := do
  let (inst,symbol) := row
  let some (proc,source) := bodies.get inst.name
    | throw s!"unknown procedure '{inst.name}'"
  return (instantiate dispatch proc inst symbol,source)

/-- Take an already built dispatch so Lean does not rebuild the name
    index in the callback for each instance. -/
private def Dispatch.concrete (d : Dispatch) (instances : List ProcInstance) : List ProcInstance :=
  instances.map fun inst => (d.names.lookup inst).elim inst fun name => ⟨name, []⟩

/-- Only the three interprocedural safety checks consume these views. Slots,
    source locations, control flow and unwind masks come from the checked body.
    Execution and native lowering continue to use the original program. -/
def prepare (p : Checked) (instances : List ProcInstance) (sources : List Proc) :
    Result (Checked × List ProcInstance × List Proc) := do
  let named := nameInstances p instances
  if named.isEmpty then return (p, instances, sources)
  let dispatch := dispatchFor p named
  let bodies := sourceIndex p.procs sources
  let additional ← named.mapM (view dispatch bodies)
  let original := p.procs.map (bindCalls dispatch [])
  let (procs, origins) := additional.unzip
  let concrete := dispatch.concrete instances
  return ({p with procs := original ++ procs}, concrete, sources ++ origins)

end Vive.Core.AdmissionInstances
