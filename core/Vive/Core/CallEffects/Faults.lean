-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation
import Vive.Core.Foreign.Parameters

/-! Local fault boundaries used by the type checker and native emitter. -/
namespace Vive.Core

/-- A faulting call transfers its actuals. All other live caller slots unwind. -/
def Instr.faultArgsWith (blocked : String → List Ty → Bool) : Instr → Option (List Nat)
  | .fault | .step (.hash ..) .. => some []
  | .step (.equal a b) .. | .step (.compareKeys _ a b) .. => if a == b then none else some []
  | .step (.call name types args _) .. => if blocked name types then some args else none
  | _ => none

/-- Specialize the transfer to a name list. An empty list leaves only local faults. -/
@[inline] def Instr.faultArgs (faulty : List String) (ins : Instr) : Option (List Nat) :=
  inline <| ins.faultArgsWith fun name _ => faulty.contains name

def Proc.lendsStore (d : Proc) : Bool :=
  (d.nativeLeaf matches some (.indirect _)) &&
    (d.firstOwnerEdit?.isSome || d.args.any (fun s => Foreign.isStore s.ty && s.methodMode == .edit))

/-- Import and reentry boundaries share the same fault policy in typing and lowering. -/
def Proc.nativeFault (d : Proc) : Bool :=
  if let some (.linked w) := d.nativeLeaf then w.mayFault else d.lendsStore

end Vive.Core
