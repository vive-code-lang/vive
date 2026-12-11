-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.SystemOp.Command
import ViveProofs.CoreSyntax.SystemOp.Scope
import ViveProofs.CoreSyntax.View.Dispatch

/-! System opcodes take the ordinary word or bank route. Each
    spelling avoids the qualified integer, lane, floating and
    protocol namespaces of the checked decoder. -/
namespace ViveProofs.CoreSyntax.SystemOp
open Vive.Core
open Check (OperandScope resolveOp)

def transfer (s : OperandScope) (src target : Nat) : Result Op := do
  if src == target then throw "a move needs distinct slots"
  if (s.slot src).ty.isBorrowed then throw "borrowed values cannot be moved"
  Check.expectTy (s.slot target) (s.slot src).ty
  return .move src target

def Command.read (s : OperandScope) (cmd : Command) : Result Op := do
  let dst := fun n => s.typed n .word
  let own := fun n => s.typed n .owner
  match cmd with
  | .set d x => return .set (← dst d) (← s.word x)
  | .ctz d x => return .countZeros .low (← dst d) (← s.word x)
  | .alloc d x => return .alloc (← own d) (← s.word x)
  | .grow d x => return .reserve (← own d) (← s.word x)
  | .binary f d x y => return .bin f.value (← dst d) (← s.word x) (← s.word y)
  | .cmp f x y => return .cmp f.value (← s.word x) (← s.word y)
  | .load d src i => return .load (← dst d) (← own src) (← s.word i)
  | .store d i x => return .store (← own d) (← s.word i) (← s.word x)
  | .move x y => transfer s (←s.index x) (←s.index y)
  | .release d => return .drop (← own d)
  | .clear x => return .clear (← s.index x)
  | .copy .. | .save .. | .restore .. | .cleanup => return .bank (← Vive.Frontend.bankOperation (names s.decl) cmd.words)

theorem reader (cmd : Command) (p : Program) (s : OperandScope) :
    resolveOp p s cmd.words = cmd.read s := by
  cases cmd
  case copy | save | restore | cleanup =>
    apply bank_reader
    simp only [Command.opcode]
    decide
  case binary f _ _ _ =>
    obtain ⟨_,_,sel⟩ := f
    cases sel <;> rfl
  case cmp f _ _ =>
    obtain ⟨_,_,sel⟩ := f
    cases sel <;> rfl
  all_goals rfl

end ViveProofs.CoreSyntax.SystemOp
