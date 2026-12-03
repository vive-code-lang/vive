-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Buffers
import Vive.Core.Check.OperandTypes.Sparse
import Vive.Core.Check.Resolve

namespace Vive.Core.Check.OperandScope
open Result

theorem Matched.storage (m : Matched d g) (tickets : RootNames d g) (origin : d.decl.origin = g.caller.origin)
    (lookup : SameLookup records g.records) : Ensures (Typing.HasOperands g) (resolveStorageOp records d words) := by
  unfold resolveStorageOp
  split
  · simpa using m.sparse tickets origin lookup
  apply through m.buffers
  intro op typed_
  split <;> simp only [ensures_bind,ensures_pure] <;> intros <;> exact typed_

end Vive.Core.Check.OperandScope
