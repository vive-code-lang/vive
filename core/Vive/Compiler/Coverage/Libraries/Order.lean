-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Compiler.Correspondence.Catalog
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

def order? (p : Checked) (proc : CheckedProc) (catalog? : Option Correspondence.Catalog) : Option Value := do
  unless Order.Operation.min.shape proc || Order.Operation.within.shape proc do none
  let catalog ← catalog?
  let .ok (some (.value source)) := catalog proc.decl.name | none
  let (_,t) ← source.fn.params[0]?
  unless source.fn.params.all (fun u => u.2 == t) do none
  let interval ← source.types.domain t
  let d ← Order.Domain.get? interval.lower interval.upper
  for q in Order.Operation.all do
    if source.fn.result != (if q.boolean then .named "Bool" else t) then continue
    if let some c := Order.certify? p proc q d then
      let rule := if q.boolean then "S-INFER-007" else "VC-001"
      return report rule ("order." ++ q.name) c.worker.cost.fixed
        ["Vive.Core.Reference.Library.Adapter.Implementation.executes","Vive.Core.Reference.Library.Order.exact_value"]
        [orderMeaning q,s!"Rejects any argument outside {d.lo}..{d.hi}, preserving the input slots and memory"]
        ["Input words use the declared domain’s signedness and the result slot is vacant"]
  none

end Vive.Compiler.Coverage.Libraries
