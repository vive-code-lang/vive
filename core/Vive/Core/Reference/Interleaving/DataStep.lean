-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import Vive.Core.Reference.Interleaving.Launch
import Vive.Core.Reference.Scheduler.FrameStep

namespace Vive.Core.Reference.Interleaving
open Scheduler (Task World Activation)
open Vive.Runtime.Service (RunOptions)

/-- An ordinary primitive can change the slot values, bank contents,
    memory and allocation receipts. Protocols, grants, continuations
    and the bank array's width stay fixed. -/
inductive DataStep (cfg : RunOptions) (policy : RunPolicy) (a : Activation) (w : World)
    (op : Op) (yes no : Nat) : Task × World → Prop where
  | denied (get : Scheduler.allocation? a.frame.proc.decl (.step op yes no) = some (i,no,issue))
      (blocked : Scheduler.allocationDenied cfg a i issue = true) :
      DataStep cfg policy a w op yes no (.active {a with frame := {a.frame with pc := no}},w)
  | applied {banks : Array System.Row} (raw : runOp policy a.frame.slots w.memory op = .ok e)
      (width : banks.size = a.banks.size) :
      DataStep cfg policy a w op yes no
        (.active {a with frame := {a.frame with pc := if e.ok then yes else no,slots := e.slots},banks},
         {w with memory := e.mem,allocations})

theorem frame_data (site : a.frame.proc.code[a.frame.pc]? = some (.step op yes no))
    (plain : ∀ name ts args windows, op ≠ .call name ts args windows)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok result_) :
    DataStep cfg policy a w op yes no result_ := by
  rcases Scheduler.preflight ran with ⟨_,_,_,get,blocked,rfl⟩ | ran
  · rw [hit site] at get
    obtain ⟨_,_,eq,_⟩ := Scheduler.allocation_refusal get
    cases eq
    exact .denied get blocked
  · obtain ⟨_,move,done⟩ := Result.bind_ok ran
    rw [Machine.advance_primitive site plain] at move
    obtain ⟨_,raw,end_⟩ := Result.bind_ok move
    cases end_
    dsimp only at done
    rw [hit site] at done
    clear ran move
    cases op <;> try contradiction
    all_goals dsimp only [Scheduler.allocation?,bind,Except.bind,pure,Except.pure] at done
    case' reserve i _ =>
      cases owner : a.frame.proc.decl.slots[i]!.ty == Ty.owner <;>
        simp only [owner,Bool.false_eq_true,↓reduceIte] at done
    all_goals cases done; exact .applied raw (by simp <;> split <;> simp)

end Vive.Core.Reference.Interleaving
