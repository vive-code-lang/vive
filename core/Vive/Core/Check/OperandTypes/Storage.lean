-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Buffers
import Vive.Core.Check.OperandTypes.Sparse
import Vive.Core.Check.Resolve.Word
import Vive.Core.Check.Resolve.Storage

namespace Vive.Core.Check.OperandScope
open Result

theorem Matched.storage (m : Matched d g) (tickets : RootNames d g) (origin : d.decl.layoutSite = g.caller.layoutSite)
    (lookup : SameLookup records g.records) : Ensures (Typing.HasOperands g) (resolveStorageOp records d words) := by
  unfold resolveStorageOp
  split
  · simpa using m.sparse tickets origin lookup
  apply through m.buffers
  intro op typed_
  split <;> simp only [ensures_bind,ensures_pure] <;> intros <;> exact typed_

theorem Matched.wordOp (m : Matched d g) : Ensures (Typing.HasOperands g) (resolveWordOp d words) := by
  opcodeCases resolveWordOp
  all_goals repeat' first | exact ensures_throw _ | split
  all_goals repeat' first | resolvedTerm m | apply (ensures_pure _).mpr
  all_goals apply operands
  all_goals repeat' first | assumption | rfl | constructor

end Vive.Core.Check.OperandScope
