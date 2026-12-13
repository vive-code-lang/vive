-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.Order.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def orderMeaning : Order.Operation → String
  | .min => "Returns the original word with the smaller mathematical integer value"
  | .max => "Returns the original word with the larger mathematical integer value"
  | .same => "Returns the equality predicate on two integers"
  | .less => "Returns their strict ordering predicate"
  | .within => "Tests the closed interval, returning false for reversed bounds"

def order? (p : Checked) (proc : CheckedProc) : Option Value := do
  unless Order.Operation.min.shape proc || Order.Operation.within.shape proc do none
  let d ← Order.Domain.get? 0 (2^64-1)
  for q in Order.Operation.all do
    if let some c := Order.certify? p proc q d then
      let rule := if q.boolean then "S-INFER-007" else "VC-001"
      return report rule ("order." ++ q.name) c.worker.cost.fixed
        ["Vive.Core.Reference.Library.Adapter.Implementation.executes","Vive.Core.Reference.Library.Order.exact_value"]
        [orderMeaning q,"Preserves the input slots and memory"]
        ["Unsigned 64-bit inputs and a vacant result slot"]
  none

end Vive.Compiler.Coverage.Libraries
