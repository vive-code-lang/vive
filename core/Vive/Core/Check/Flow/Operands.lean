-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands

/-! Operand roles determine where occupancy and live loans can change
    and which reads an exclusive view can block. -/
namespace Vive.Core.Check.Flow

/-- A call can change the lifetime of an actual on either exit. -/
@[inline] def changed : IR.Role → Bool
  | .read | .address => false
  | _ => true

@[inline] def refreshAll (op : Op) := op matches .bank .cleanup

@[inline] def inspectedRole (r : IR.Role) := r matches .read | .update | .address | .actual

/-- In-place partitions keep the same storage. Check reads of their fields,
    including words used as register operands. -/
def inspectionInputs (op : Op) := op.foldOperands []
  (fun xs role i => if inspectedRole role then i :: xs else xs)
  (fun xs w => match w with | .reg i => i :: xs | .lit _ => xs)

end Vive.Core.Check.Flow
