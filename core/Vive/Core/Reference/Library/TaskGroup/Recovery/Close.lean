-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Recovery.Resume

/-! Each refused close adds one record to the actual provider log.
    The completed execution therefore contains finitely many
    refusals and one acknowledged release of the descriptor. -/
namespace Vive.Core.Reference.Library.TaskGroup.Recovery

open Provider (Execution Invocation recording Attempt)
open Dialogue (Exchange emitted)
variable {s : Scope} {oracle : Provider.Oracle σ} {load : σ → Store}

private theorem grows {h k : σ × List Exchange}
    (run : Execution p policy (recording oracle emitted) f stack m h stop mem k) : h.2.length ≤ k.2.length := by
  have step {f stack m h k next} (turn : Provider.Step p policy (recording oracle emitted) f stack m h next k) :
      h.2.length ≤ k.2.length := by
    cases turn with
    | ordinary _ => exact Nat.le_refl _
    | foreign sent => cases sent with | dispatch _ _ _ _ reply => simp [reply.2]
  induction run with
  | stop last => exact step last
  | next edge _ ih => exact Nat.le_trans (step edge) ih

def replies (s : Scope) (jobs : Value) (n : Nat) :=
  List.replicate n (event s .close jobs false) ++ [event s .close jobs true]

def closes (s : Scope) (oracle : Provider.Oracle σ) (jobs : Value) (m : Memory) (h : σ) (n : Nat) (k : σ) :=
  Attempt oracle true (.external SharedCell.Operation.close.symbol) (rawArgs s .close) m h n (answer s .close jobs true m) k

theorem Linked.closing (l : Linked p q) (ports : Ports p oracle load s.id.queue s.element)
    (ty : l.element = s.element) {h k : σ × List Exchange} (state : s.ready load jobs flag h.1)
    (run : Execution p policy (recording oracle emitted) (l.wait s) [] m h stop mem k) :
    ∃ n, closes s oracle jobs m h.1 n k.1 ∧ k.2 = h.2 ++ replies s jobs n ∧
      stop = .returned true (result jobs) ∧ load k.1 = s.state .closed flag ∧ mem = SharedCell.dispose m := by
  obtain ⟨reply,mid,u,call,tail⟩ := (l.repeat_ s).mp run
  obtain ⟨ok,⟨sent,logged⟩,⟨slots,rfl,seen⟩,effect⟩ := l.closed ports ty state call
  simp only [Provider.Continues,l.resumes s seen] at tail
  cases ok with
  | true =>
    obtain ⟨rfl,rfl,rfl⟩ := l.end_.mp tail
    exact ⟨0,.stop sent (fun _ => rfl),logged,rfl,effect⟩
  | false =>
    obtain ⟨same,rfl⟩ := effect
    obtain ⟨n,more,log,done_⟩ := Linked.closing l ports ty (h := u) (same.trans state) tail
    refine ⟨n+1,.again rfl sent rfl more,?_,done_⟩
    simp [log,logged,replies,List.replicate_succ]
termination_by k.2.length - h.2.length
decreasing_by
  have prior := grows tail
  have added := congrArg List.length logged
  simp only [List.length_append,List.length_cons,List.length_nil] at added
  omega

end Vive.Core.Reference.Library.TaskGroup.Recovery
