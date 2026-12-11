-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.MethodIndex
import Vive.Core.IR.BodyFlow
import Vive.Core.Requirements.Predicate

/-! Concrete callees and the type bounds of their selected implementations. -/
namespace Vive.Core

/-- A nominal implementation can add bounds on the arguments forwarded by its receiver. -/
def Checked.checkMethodBounds (p : Checked) (inst target : ProcInstance) : Result Unit := do
  if target.name != inst.name && !target.types.isEmpty then
    let q ← p.procedure target.name
    Requirements.checkArguments p.records q.decl (q.decl.params.zip target.types)

def Checked.selectMethod (p : Checked) (inst : ProcInstance) : Result ProcInstance := do
  let target ← p.methods.select inst
  p.checkMethodBounds inst target
  return target

def Checked.selectCallees (p : Checked) (sites : List ProcInstance) : Result (List ProcInstance) :=
  if p.methods.isEmpty then .ok sites else sites.mapM p.selectMethod

def CheckedProc.calleesAt (proc : CheckedProc) (types : List Ty) : Result (List ProcInstance) := do
  return ProcInstance.atSites (← proc.callSites) (proc.decl.params.zip types)

/-- Use a single procedure index throughout a concrete traversal. -/
def Checked.indexedCallees (p : Checked) (index : Std.HashMap String CheckedProc) (inst : ProcInstance)
    (select := p.selectCallees) : Result (List ProcInstance) := do
  let some q := index[inst.name]? | throw s!"unknown procedure '{inst.name}'"
  select (← q.calleesAt inst.types)

/-- A batch of concrete calls uses one snapshot of the imported and local bindings. -/
structure MethodReader where
  lookup : String → Option ProcedureBindings
  select : List ProcInstance → Result (List ProcInstance)
  selectMethod : ProcInstance → Result ProcInstance

abbrev Checked.methodReader (p : Checked) (_width : Nat) : MethodReader :=
  ⟨fun n => p.methods.lookup n, p.selectCallees, p.selectMethod⟩

private def preparedMethods (p : Checked) (width : Nat) : MethodReader :=
  let index := (p.methods.index width).read
  let select := fun (i : ProcInstance) => do
    let target ← (index.choice i ProcedureBindings.receiverTarget?).resolve i
    p.checkMethodBounds i target
    return target
  { lookup := index.lookup
    selectMethod := select
    select := fun sites => if p.methods.isEmpty then .ok sites else sites.mapM select }

@[csimp] private theorem reader_eq : Checked.methodReader = preparedMethods := rfl

end Vive.Core
