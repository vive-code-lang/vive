-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Backward
import Vive.Core.IR.Operation
import Vive.ControlFlow.Reachable

namespace Vive.Core

/-- Least fixed point of a monotone backward bit-set transfer. Borrow checking
    and scalar live-out analysis choose their own reads, kills and edge facts. -/
def backwardBits (code : Array Instr) (transfer : Nat → Array Nat → Nat) : Array Nat :=
  Analysis.Backward.solve code.size (fun pc => code[pc]!.successors) transfer

/-- Control-flow facts derived from one allocated checked procedure. -/
structure ProcFlow where
  live : Array Bool
  calls : List (String × List Ty)
  allReachable : Bool

@[inline] def ProcFlow.selectLive (code : Array Instr) (live : Array Bool)
    (select : Instr → Nat → Option α) : List α := Id.run do
  let mut rows := []
  for h : pc in [:live.size] do
    if live[pc] then
      if let some row := select code[pc]! pc then rows := row :: rows
  return rows.reverse

def ProcFlow.ofCode (code : Array Instr) : Result ProcFlow := do
  let live ← (Vive.ControlFlow.reachable code.size fun pc => Instr.successors code[pc]!).mapError
    fun pc => s!"invalid value branch target {pc}"
  let calls := selectLive code live fun ins _ => match ins with
    | .step (.call name args _ _) .. => some (name, args)
    | _ => none
  return ⟨live,calls,live.all id⟩

end Vive.Core
