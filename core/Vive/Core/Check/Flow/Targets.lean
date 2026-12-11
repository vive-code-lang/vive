-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

/-! Identify sites where competing arrivals require a saved frame. -/
namespace Vive.Core.Check.Flow

/-- Visit each edge once. A continuing refusal can queue a newer success
    before the pending one runs, so register that success twice. -/
@[inline] def foldTargets (code : Array Instr) (ins : Instr) (rows : α) (add : α → Nat → α) : α :=
  match ins with
  | .jump dst => add rows dst
  | .step op yes no =>
    let out := add rows yes
    if op.canTakeFailure then
      let out := add out no
      if code[no]? matches some (.jump _) | some (.step ..) then add out yes else out
    else out
  | _ => rows

def countTargets (code : Array Instr) (counts : Array Nat) (ins : Instr) :=
  foldTargets code ins counts (fun rows dst => rows.modify dst (·+1))

def predecessors (code : Array Instr) :=
  let counts := code.foldl (countTargets code) (Array.replicate code.size 0)
  if code.isEmpty then counts else counts.modify 0 (·+1)

end Vive.Core.Check.Flow
