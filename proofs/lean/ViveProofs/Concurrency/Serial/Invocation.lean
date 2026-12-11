-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallExecution
import ViveProofs.Concurrency.Serial.Family

/-! Split a completed serial call at the return of the callee. Its
    actual step count and the remaining fuel add up to the budget
    after the call instruction. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference Machine ParallelReturn

private theorem followed (closed : Closed p P) (path : Span p policy n x y) :
    Within.after P x → Within.after P y := by
  induction path with
  | nil => exact id
  | next step _ ih => exact fun before => ih (Within.follow before closed step)

def restored (f : Frame) (arm : Parallel.Arm) (pc : Nat) (out : Slots) :=
  {f with pc,slots := restoreArgs (moveArgs f.slots arm.slots) arm.slots out}

theorem invocation {arm : Parallel.Arm} (quiet : Quiet p arm.name)
    (site : f.proc.code[f.pc]? = some (.step (.call arm.name types arm.slots []) y n))
    (run : exec p policy fuel f stack m = .ok (result,z)) :
    ∃ child k rest tag out v, findProc p arm.name = .ok child ∧ k+rest+1 = fuel ∧
      exec p policy k (frame child (Interleaving.gather f.slots arm)) [] m = .ok (.returned tag out,v) ∧
      exec p policy rest (restored f arm (if tag then y else n) out) stack v = .ok (result,z) := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    rw [exec] at run
    obtain ⟨_,move,rest⟩ := Result.bind_ok run
    simp only [advance,site,prepare_empty,bind,Except.bind] at move
    cases call : findProc p arm.name <;> simp only [call] at move
    · contradiction
    split at move
    · contradiction
    cases move
    obtain ⟨k,lt,stop,v,path,after⟩ := Span.separate (ks := []) rest
    cases stop with
    | fault =>
      have closed : Closed p (Interference.Member p arm.name) := fun mem site child => mem.invokes site child
      obtain ⟨q,member,issue⟩ := followed closed path ⟨⟨_,.root List.mem_cons_self,call⟩,by simp⟩
      exact (issue (quiet q member)).elim
    | returned tag out =>
      exact ⟨_,k+1,fuel-(k+1),tag,out,v,rfl,by omega,path.exec_stop (Nat.le_refl _),after⟩

end ViveProofs.Concurrency.Serial
