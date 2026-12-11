-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.MethodBindings
import Vive.Core.IR.ProcInstance

namespace Vive.Core

/-- Exact overrides already name a concrete body. Receiver and family
    implementations can forward type arguments to a different generic. -/
inductive MethodChoice where
  | exact (target : String)
  | forward (target : ProcInstance)
  | original
  | missing

/-- The receiver lookup decides when a policy is fixed. An open caller
    can defer a receiver that might lose to an exact override. -/
@[inline] def ProcedureBindings.choose (b : ProcedureBindings) (types : List Ty)
    (receiver? : ProcedureBindings → List Ty → Option String) : MethodChoice :=
  if let some target := b.targets.lookup types then .exact target
  else if let some target := receiver? b types then .forward ⟨target,types.tail⟩
  else if b.hasDefault then .original
  else if let some (target,args) := b.familyTarget? types then .forward ⟨target,args⟩
  else .missing

def ProcInstance.unbound (inst : ProcInstance) : String :=
  s!"no implementation for '{inst.spelling}'"

/-- Unbound ordinary procedures and generic defaults keep their own body. -/
def MethodTable.select (methods : MethodTable) (inst : ProcInstance) : Result ProcInstance := do
  let some bindings := methods.lookup inst.name | return inst
  match bindings.choose inst.types ProcedureBindings.receiverTarget? with
  | .exact n => return ⟨n,[]⟩
  | .forward target => return target
  | .original => return inst
  | .missing => throw inst.unbound

end Vive.Core
