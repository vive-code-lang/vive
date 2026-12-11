-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Operands

/-! Elaboration introduces loan and synchronization commands whose
    opcodes contain spaces. They cannot be a physical source token. -/
namespace Vive.Core.Check

def resolveGeneratedOp (records : List Record) (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  match words with
  | [op@"lend octets", view, src] | [op@"return octets", view, src] =>
    let root ← i src
    let dst ← i view
    unless (d.slot root).ty.lendsOctets (d.slot dst).ty do throw "incompatible octet loan"
    if op == "lend octets" && (d.slot root).ty.sharesOctets (d.slot dst).ty then
      return .host (.shareBytes dst root)
    return if op == "lend octets" then .lendOctets dst root else .returnOctets dst root ((d.slot dst).ty == .mutbytes)
  | "end loans" :: loans => return .endLoans (← loans.mapM i)
  | [op@"lend elements", view, src] | [op@"return elements", view, src] =>
    let root ← i src
    let dst ← i view
    let ty := (d.slot dst).ty
    if op == "lend elements" && (d.slot root).ty.sharesOctets ty then
      return .host (.shareBytes dst root)
    let some (count,elem) := (d.slot root).ty.elementLoan? ty records | throw "incompatible element loan"
    return .object (if op == "lend elements" then .lend dst root count elem
      else .restore root dst count elem ty.isExclusiveView)
  | ["parallel dispatch"] => return .joinStart
  | _ => malformedInstruction words

end Vive.Core.Check
