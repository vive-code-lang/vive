-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.SystemOp.Command
import ViveProofs.CoreSyntax.SystemOp.Scope

/-! System opcodes take the ordinary word or bank route. Each
    spelling avoids the qualified integer, lane, floating and
    protocol namespaces of the checked decoder. -/
namespace ViveProofs.CoreSyntax.SystemOp
open Vive.Core
open Check (OperandScope resolveOp)

def Plain (w : String) := '.' ∉ w.toList

theorem Plain.integer (plain : Plain w) : IntFn.parse? w = none := by
  unfold Plain at plain
  unfold IntFn.parse?
  split <;> first | rfl | exact (plain (by decide)).elim

theorem Plain.lane (plain : Plain w) : IR.LaneOp.parse? w = none := by
  cases h : IR.LaneOp.parse? w with
  | none => rfl
  | some op =>
    exfalso
    rw [(IR.LaneOp.parse?_iff ..).mp h] at plain
    apply plain
    rw [IR.LaneOp.spelling]
    exact List.mem_append_left _ (by decide)

theorem Plain.float (plain : Plain w) : w.startsWith "fp." = false := by
  apply Bool.eq_false_iff.mpr
  intro mark
  obtain ⟨_,eq⟩ := (Text.startsWith_iff ..).mp mark
  apply plain
  rw [eq]
  exact List.mem_append_left _ (by decide)

theorem Plain.dot (plain : Plain w) : w.contains '.' = false := by
  exact Bool.eq_false_iff.mpr (fun h => plain ((Text.contains_iff ..).mp h))

theorem Command.plain (cmd : Command) : Plain cmd.opcode := by
  cases cmd <;> simp only [Plain,Command.opcode]
  case binary f _ _ _ =>
    obtain ⟨word,_,sel⟩ := f
    change '.' ∉ word.toList
    cases sel <;> decide
  case cmp f _ _ =>
    obtain ⟨word,_,sel⟩ := f
    change '.' ∉ word.toList
    cases sel <;> decide
  all_goals decide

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
  have integer := cmd.plain.integer
  have lane := cmd.plain.lane
  have fp := cmd.plain.float
  have dot := cmd.plain.dot
  cases cmd <;> simp only [Command.opcode] at integer lane fp dot
  all_goals simp [resolveOp,Command.words,Command.opcode,Command.fields,integer,lane,fp,dot]
  case binary f _ _ _ =>
    obtain ⟨_,_,sel⟩ := f
    cases sel <;> rfl
  case cmp f _ _ =>
    obtain ⟨_,_,sel⟩ := f
    cases sel <;> rfl
  all_goals rfl

end ViveProofs.CoreSyntax.SystemOp
