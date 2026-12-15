-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Permissions

namespace Vive.Core.Typing

/-- Expose the required duties of a primitive or a call. Discard empty
    lists before reducing the remaining opcode equations. -/
macro "dutyCases " op:ident " at " req:ident : tactic => `(tactic| (
  cases $op:ident
  case' scalar => cases ‹ScalarOp Nat Arg›
  case' object => cases ‹ObjectOp Nat Arg›
  case' relateRefs => cases ‹RefRelation›
  case' fillRange => cases ‹Option Arg›
  all_goals try exact (List.not_mem_nil $req).elim
  all_goals dsimp only [usedBy] at $req:ident
))

end Vive.Core.Typing
