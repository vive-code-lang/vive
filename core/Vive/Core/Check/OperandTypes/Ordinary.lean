-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Arrays
import Vive.Core.Check.OperandTypes.Bytes
import Vive.Core.Check.OperandTypes.Generated
import Vive.Core.Check.OperandTypes.Storage
import Vive.Core.Check.OperandTypes.Values
import Vive.Core.Check.OperandTypes.Word
import Vive.Core.Check.Resolve.Opcode

/-! Each grammar section supplies its operand proof independently.
    Only synthesized loan endings defer typing to the flow checker. -/
namespace Vive.Core.Check.OperandScope
open Result

theorem Matched.ordinary (m : Matched d g) (tickets : RootNames d g) (origin : d.decl.layoutSite = g.caller.layoutSite)
    (lookup : SameLookup p.records g.records) :
    Ensures (Resolved g) (resolveOrdinaryOp p d words) := by
  unfold resolveOrdinaryOp
  split <;> simp only [present m.primitiveWord,present m.bytes,present (m.arrays lookup),
    present (m.references origin lookup),present (m.compact tickets origin lookup),
    present (m.storage tickets origin lookup),present (m.data origin lookup),m.generated lookup,
    malformedInstruction,ensures_throw]

end Vive.Core.Check.OperandScope
