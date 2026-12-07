-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.IR.ControlFlow

namespace Vive.Core.SlotUse

def argUses (i : Nat) : Arg → Bool
  | .reg j => i == j
  | .lit _ => false

/-- Scheduler and bank operations have implicit frame effects. Ordinary operations
    use the shared operand fold. Variable-length operands use short-circuit membership. -/
def disjoint (slot : Nat) : Op → Bool
  | .bank _ | .protocol _ | .choice | .joinStart => false
  | .pack i fields | .unpack i fields => i != slot && !fields.contains slot
  | .fromWords i words => i != slot && !words.any (argUses slot)
  | .call _ _ actuals windows => !actuals.contains slot &&
      !windows.any (fun w => argUses slot w.start || argUses slot w.count)
  | op => op.foldOperands true (fun apart _ i => apart && i != slot)
      (fun apart a => apart && !argUses slot a)

private def bit (i : Nat) : Nat := 1 <<< i

/-- Scalar values observed before replacement, including on refused calls.
    Loans and non-word lifetimes are never summarized as redundant scratch. -/
def liveBefore (p : CheckedProc) (readFits : Nat → Bool) : Array Nat := Id.run do
  let allSlots := (1 <<< p.decl.slots.length) - 1
  let reads := p.code.map fun ins => match ins with
    | .ret ok => p.decl.args.zipIdx.foldl (fun mask (s,i) =>
        if p.decl.liveOnExit ok s then mask ||| bit i else mask) 0
    | .step (.drop _) .. | .step (.clear _) .. => 0
    | .step (.bank _) .. | .step (.protocol _) .. | .step .joinStart .. => allSlots
    | .step op .. => op.foldOperands 0 (fun m r i => if r == .write then m else m ||| bit i)
        (fun m a => match a with | .reg i => m ||| bit i | _ => m)
    | _ => 0
  let mustWrite := p.code.map fun
    | .step op .. => op.foldOperands 0 (fun m r i => if r == .write || r == .clear || r == .take then m ||| bit i else m)
        (fun m _ => m)
    | _ => 0
  return backwardBits p.code fun pc live => Id.run do
    let after := (SSA.successors p.code[pc]!).foldl (fun m (dst,edge) =>
      let xs := live[dst]!
      if edge == .refusal && readFits pc && (p.code[pc]! matches .step (.byteLoad ..) ..) then m
      else m ||| (if edge == .success then xs ^^^ (xs &&& mustWrite[pc]!) else xs)) 0
    return reads[pc]! ||| after

end Vive.Core.SlotUse
