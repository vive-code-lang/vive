-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Worker
import Vive.Core.Compaction.Finish.Cost

/-! Compose exact completion thresholds. A nested invocation consumes
its own entire budget before the caller resumes. -/
namespace Vive.C.Compaction.Worker
open Core.Compaction.Finish (Budget)

def Completes (w : Worker) (lookup : Lookup) (pc : String) (s : State α) (out : Exit α) :=
  Budget (fun n => w.run lookup n pc s) none (some out) out.steps

variable {w : Worker} {s t : State α} {lookup : Lookup} {out : Exit α}

theorem Completes.result (done : w.Completes lookup pc s out) (n : Nat) :
    w.run lookup n pc s = if out.steps ≤ n then some out else none := done n

theorem Completes.ret (at_ : w.fetch pc = some (.ret b)) : w.Completes lookup pc s ⟨b,s,1,[]⟩ := by
  apply Budget.one
  · rw [run]
  · intro n
    rw [run]
    simp [step,at_]

theorem Completes.before (tail : w.Completes lookup dst t out)
    (at_ : w.step pc s = some (.go dst t freed)) :
    w.Completes lookup pc s (out.after 1 freed) := by
  intro n
  cases n with
  | zero => simp [run,Exit.after]
  | succ n =>
    dsimp only
    rw [run,at_]
    dsimp only [bind,Option.bind]
    rw [tail.result n]
    simp only [Exit.after,Nat.add_le_add_iff_right]
    split <;> rfl

theorem Completes.transfer (tail : w.Completes lookup dst t out)
    (at_ : w.fetch pc = some (.transfer b)) (move : b.apply s = some (dst,t)) :
    w.Completes lookup pc s (out.after 1 []) :=
  tail.before (by simp [step,at_,move])

theorem Completes.test (tail : w.Completes lookup dst t out)
    (at_ : w.fetch pc = some (.test op yes no)) (move : op.step s yes no = some (.go dst t freed)) :
    w.Completes lookup pc s (out.after 1 freed) :=
  tail.before (by simp [step,at_,move])

theorem Completes.jump (tail : w.Completes lookup dst s out) (at_ : w.fetch pc = some (.jump dst)) :
    w.Completes lookup pc s (out.after 1 []) :=
  tail.before (by simp [step,at_])

theorem Completes.called {child : Worker} {result : Exit α} {args : Passing}
    (action : w.step pc s = some (.call fn args yes no))
    (callee : lookup fn = some child) (params : args.bind child.params s = some frame)
    (called : child.Completes lookup child.entry frame.entry result)
    (rest : w.Completes lookup (if result.ok then yes else no) (frame.resume result.state) out) :
    w.Completes lookup pc s (out.after (result.steps + 1) result.effects) := by
  intro n
  cases n with
  | zero => simp [run,Exit.after]
  | succ n =>
    dsimp only
    rw [run,action]
    simp only [bind,Option.bind,callee,params]
    rw [called.result n]
    by_cases ok : result.steps ≤ n
    · simp only [if_pos ok]
      rw [rest.result (n-result.steps)]
      have eq : out.steps ≤ n-result.steps ↔ (out.after (result.steps+1) result.effects).steps ≤ n+1 := by
        simp only [Exit.after]
        omega
      simp only [←eq]
      split <;> rfl
    · have short : ¬(out.after (result.steps+1) result.effects).steps ≤ n+1 := by
        simp only [Exit.after]
        omega
      simp only [if_neg ok,if_neg short]

theorem Completes.invoke {child : Worker} {result : Exit α} {args formals : Operands}
    (at_ : w.fetch pc = some (.invoke fn args yes no))
    (callee : lookup fn = some child) (params : child.formals = some formals)
    (called : child.Completes lookup child.entry (args.copy formals s (fun _ => none)) result)
    (rest : w.Completes lookup (if result.ok then yes else no) (formals.copy args result.state s) out) :
    w.Completes lookup pc s (out.after (result.steps + 1) result.effects) := by
  let frame : Invocation α := ⟨args.copy formals s (fun _ => none),fun t => formals.copy args t s⟩
  have action : w.step pc s = some (.call fn (.pair args) yes no) := by simp [step,at_]
  have binds : (Passing.pair args).bind child.params s = some frame := by
    change pairFormals _ = _ at params
    simp [Passing.bind,params,frame]
  exact Completes.called action callee binds called rest

theorem Completes.apply_ {child : Worker} {result : Exit α}
    (at_ : w.fetch pc = some (.apply_ fn args yes no))
    (callee : lookup fn = some child) (params : routes s args child.params = some rs)
    (called : child.Completes lookup child.entry (send s rs) result)
    (rest : w.Completes lookup (if result.ok then yes else no) (receive s result.state rs) out) :
    w.Completes lookup pc s (out.after (result.steps + 1) result.effects) := by
  let frame : Invocation α := ⟨send s rs,fun t => receive s t rs⟩
  have action : w.step pc s = some (.call fn (.list args) yes no) := by simp [step,at_]
  have binds : (Passing.list args).bind child.params s = some frame := by simp [Passing.bind,params,frame]
  exact Completes.called action callee binds called rest

theorem Completes.exec (done : w.Completes (fun _ => none) pc s out) :
    Budget (fun n => w.exec n pc s) none (some (out.ok,out.state)) out.steps := by
  intro n
  unfold Worker.exec
  dsimp only
  rw [done.result n]
  split <;> rfl

end Vive.C.Compaction.Worker
