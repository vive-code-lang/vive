-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.WorkerExecution
import Vive.Core.Reference.Interleaving.Running

/-! Split a completed serial call at the return of the callee. Its
    actual step count and the remaining fuel add up to the budget
    after the call instruction. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference Machine ParallelReturn

private theorem cut (run : exec p policy fuel f (stack ++ saved::tail) m = .ok (.returned ok slots,z)) :
    ∃ k rest result_ out v, k+rest = fuel ∧ exec p policy k f stack m = .ok (.returned result_ out,v) ∧
      exec p policy rest (resumeCaller saved result_ out) tail v = .ok (.returned ok slots,z) := by
  induction fuel generalizing f stack m with
  | zero => contradiction
  | succ n ih =>
    rw [exec,advance_with_caller] at run
    cases h : advance p policy f stack m <;> simp only [h,Except.map,bind,Except.bind] at run
    · contradiction
    rename_i next
    cases next with
    | stop result_ v =>
      cases result_ with
      | fault => cases run
      | returned tag out => exact ⟨1,n,tag,out,v,by omega,by rw [exec,h]; rfl,run⟩
    | next g ks v =>
      obtain ⟨k,left,tag,out,after,total,before,end_⟩ := ih run
      exact ⟨k+1,left,tag,out,after,by omega,by rw [exec,h]; exact before,end_⟩

def restored (f : Frame) (arm : Parallel.Arm) (pc : Nat) (out : Slots) :=
  {f with pc,slots := restoreArgs (moveArgs f.slots arm.slots) arm.slots out}

theorem invocation {arm : Parallel.Arm} (site : f.proc.code[f.pc]? = some (.step (.call arm.name types arm.slots []) y n))
    (run : exec p policy fuel f stack m = .ok (.returned ok slots,z)) :
    ∃ child k rest tag out v, findProc p arm.name = .ok child ∧ k+rest+1 = fuel ∧
      exec p policy k (frame child (Interleaving.gather f.slots arm)) [] m = .ok (.returned tag out,v) ∧
      exec p policy rest (restored f arm (if tag then y else n) out) stack v = .ok (.returned ok slots,z) := by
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
    obtain ⟨k,r,o,s,v,len,one,two⟩ := cut (stack := []) rest
    exact ⟨_,k,r,o,s,v,rfl,by omega,one,two⟩

end ViveProofs.Concurrency.Serial
