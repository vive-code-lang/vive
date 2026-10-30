-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Instantiation

/-! The source checker normally propagates a generic body's resource, worker
    and scalar-input requirements to its callers. With an exact binding, an
    invocation forwarded through another generic can have different duties.
    Give each reachable instantiation its own name in the admission graph.
    The original abstract bodies still check every open call in a library. -/
namespace Vive.Values.AdmissionInstances

private abbrev Names := List (ProcInstance × String)

def nameInstances (p : Checked) (instances : List ProcInstance) : Names := Id.run do
  let mut used := p.procs.foldl (init := ({} : Std.HashSet String)) fun names proc => names.insert proc.decl.name
  let mut named := []
  for inst in instances do
    unless inst.types.isEmpty do
      let mut name := s!"{inst.name}<{String.intercalate "," (inst.types.map Ty.spelling)}>"
      while used.contains name do name := name ++ "'"
      used := used.insert name
      named := (inst, name) :: named
  return named.reverse

def actualTypes (bindings : List (String × Ty)) (types : List Ty) :=
  if bindings.isEmpty then types else types.map (·.subst bindings)

def calls (methods : MethodTable) (named : Names) (bindings : List (String × Ty)) : Instr → Instr
  | .step (.call callee types args windows) yes no =>
    let types := actualTypes bindings types
    let target := (methods.target? callee types).orElse fun _ => named.lookup ⟨callee,types⟩
    match target with
    | some name => .step (.call name [] args windows) yes no
    | none => .step (.call callee types args windows) yes no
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
  simp [MethodTable.select, calls, MethodTable.target?, row, miss, defaultBody, instanceName, Option.orElse, pure] <;> rfl

/-- The exact slots, unwind masks and instructions checked for a named generic instance. -/
def instantiate (methods : MethodTable) (named : Names) (proc : CheckedProc)
    (inst : ProcInstance) (symbol : String) : CheckedProc :=
  let d := proc.decl
  let bindings := d.params.zip inst.types
  let concrete := fun (slot : Slot) => {slot with ty := slot.ty.subst bindings}
  let decl := {d with
    name := symbol, params := [], keyParams := [], orderParams := []
    args := d.args.map concrete, locals := d.locals.map concrete}
  {proc with decl, code := proc.code.map (calls methods named bindings)}

/-- Source and checked bodies stay in the same order when the additional views are issued. -/
def view (methods : MethodTable) (named : Names) (bodies : List (CheckedProc × Proc))
    (row : ProcInstance × String) : Result (CheckedProc × Proc) := do
  let (inst,symbol) := row
  let some (proc,source) := bodies.find? (fun pair => pair.1.decl.name == inst.name)
    | throw s!"unknown procedure '{inst.name}'"
  return (instantiate methods named proc inst symbol,source)

/-- Only the three interprocedural safety checks consume these views. Slots,
    source locations, control flow and unwind masks come from the checked body.
    Execution and native lowering continue to use the original program. -/
def prepare (p : Checked) (instances : List ProcInstance) (sources : List Proc) :
    Result (Checked × List ProcInstance × List Proc) := do
  let named := nameInstances p instances
  if named.isEmpty then return (p, instances, sources)
  let additional ← named.mapM (view p.methods named (p.procs.zip sources))
  let original := p.procs.map fun proc => {proc with code := proc.code.map (calls p.methods named [])}
  let (procs, origins) := additional.unzip
  let concrete := instances.map fun inst => (named.lookup inst).elim inst fun name => ⟨name, []⟩
  return ({p with procs := original ++ procs}, concrete, sources ++ origins)

end Vive.Values.AdmissionInstances
