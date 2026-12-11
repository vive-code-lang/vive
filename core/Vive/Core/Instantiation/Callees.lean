-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Selection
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
def Checked.indexedCallees (p : Checked) (index : Std.HashMap String CheckedProc) (inst : ProcInstance) :
    Result (List ProcInstance) := do
  let some q := index[inst.name]? | throw s!"unknown procedure '{inst.name}'"
  p.selectCallees (← q.calleesAt inst.types)

end Vive.Core
