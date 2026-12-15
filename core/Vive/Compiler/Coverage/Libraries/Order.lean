-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.Order.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def orderMeaning (input : String) : Order.Operation → String
  | .min _ => s!"Returns the original {input} with the smaller mathematical integer value"
  | .max _ => s!"Returns the original {input} with the larger mathematical integer value"
  | .same => "Returns the equality predicate on two integers"
  | .less => "Returns their strict ordering predicate"
  | .within => "Tests the closed interval, returning false for reversed bounds"

def order? (p : Checked) (proc : CheckedProc) : Option Value := do
  let args := proc.decl.args
  let input ← args.head?
  let domain ← input.ty.intDomain?
  let narrow := domain.rep.width != .u64
  let ops : List Order.Operation ← match args with
    | [_,_,out] =>
      if out.ty == .boolean then some [.same,.less]
      else if input.ty == .word then some Order.Operation.all
      else some [.min true,.max true,.min,.max]
    | [_,_,_,_] => some [.within]
    | _ => none
  let full := IntDomain.full {domain.rep with width:=.u64}
  let ranges := if domain.unrestricted || narrow then [full] else [full,domain]
  for bounds in ranges do
    let d ← Order.Domain.get? bounds.lo bounds.hi
    let d := if narrow then {d with narrow:= some domain} else d
    for q in ops do
      if let some c := Order.certify? p proc q d then
        let rule := if q.boolean then "S-INFER-007" else "VC-001"
        let sign := if d.isSigned then "Signed" else "Unsigned"
        let condition := if bounds.unrestricted then "Preserves the input slots and memory"
          else s!"Rejects any argument outside {d.lo}..{d.hi}, preserving the input slots and memory"
        return report rule ("order." ++ q.name) c.worker.cost.fixed
          ["Vive.Core.Reference.Library.Adapter.Implementation.executes","Vive.Core.Reference.Library.Order.exact_value"]
          [orderMeaning (if domain == .octet then "octet" else "word") q,condition]
          [s!"{sign} {domain.rep.bits}-bit inputs and a vacant result slot"]
  none

end Vive.Compiler.Coverage.Libraries
