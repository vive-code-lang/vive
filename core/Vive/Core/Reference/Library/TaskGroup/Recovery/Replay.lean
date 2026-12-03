-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Recovery.Issue

/-! Any supplied finite sequence of close refusals followed by a
    successful return is realized by the selected recovery loop. -/
namespace Vive.Core.Reference.Library.TaskGroup.Recovery

open Provider (Execution Invocation recording)
open Dialogue (Exchange emitted)
variable {s : Scope} {oracle : Provider.Oracle σ} {load : σ → Store}
  (l : Linked p q) (port : Ports p oracle load s.id.queue s.element) (ty : l.element = s.element)
include port ty

theorem Linked.replay (state : s.ready load jobs flag h) (t : closes s oracle jobs m h n k) (xs : List Exchange) :
    Execution p policy (recording oracle emitted) (l.wait s) [] m (h,xs)
      (.returned true (result jobs)) (SharedCell.dispose m) (k,xs ++ replies s jobs n) := by
  induction n generalizing h xs with
  | zero =>
    cases t with
    | stop issued _ =>
      have reply : Sent s oracle .close jobs true m (h,xs) (k,xs ++ replies s jobs 0) := ⟨issued,rfl⟩
      obtain ⟨slots,mem,call,got,_,rfl⟩ := l.receive (policy := policy) port ty state reply
      refine (l.repeat_ s).mpr ⟨_,_,_,call,?_⟩
      simp only [Provider.Continues,l.resumes s got,if_true]
      exact l.end_.mpr ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    cases t with
    | @again _ _ failed mid _ _ _ _ raw no tail =>
      have eq := l.pending (jobs := jobs) port ty raw no
      subst failed
      let ys := xs ++ [event s .close jobs false]
      have reply : Sent s oracle .close jobs false m (h,xs) (mid,ys) := ⟨raw,rfl⟩
      obtain ⟨slots,mem,call,got,same,rfl⟩ := l.receive (policy := policy) port ty state reply
      refine (l.repeat_ s).mpr ⟨_,_,_,call,?_⟩
      simp only [Provider.Continues,l.resumes s got,Bool.false_eq_true,if_false]
      have trace := ih (same.trans state) tail ys
      simpa [ys,replies,List.replicate_succ] using trace

end Vive.Core.Reference.Library.TaskGroup.Recovery
