-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.Fields

/-! The range count controls ordinary exhaustion. After a
    successful visit, the opening of one vacancy guarantees
    that an immediate keep or replacement can succeed. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

namespace Task
open Adapter (Diagram)
variable (t : Task)
local notation "s" => (t.scan)
local notation "r" => (t.env)
local notation "test" => (Question.test r)
theorem choose (ok bad : Tree Outcome) :
    (Plan.whenNext ok bad).eval test=(if (s).current.isSome then ok else bad).eval test := by
  cases e : (s).current
  · simp [Plan.whenNext,Diagram.eval,(s).empty e]
  · simp [Plan.whenNext,Diagram.eval,Nat.ne_of_gt ((s).live e),t.next_ok e]
theorem reused (v : Term) (ok bad : Tree Outcome) :
    (Plan.reuse v ok bad).eval test=(if (s).current.isSome then ok else bad).eval test := by
  unfold Plan.reuse; rw [choose]
  cases h : (s).current
  · rfl
  · have yes : test (.edit (Plan.later v)) := by change ((Plan.later v).result r).ok=true; rw [t.replenished h]; rfl
    simp [Diagram.eval,yes]
private theorem visit_choice (clone) :
    (Plan.visit clone).answer r =
      (if clone && (s).left≤1 || !(s).current.isSome then refuse (Plan.visit clone).input
        else success [none,Plan.tagged clone Plan.after,Plan.old]).eval test := by
  unfold Contract.answer Plan.visit
  cases clone <;> cases hit : (s).current <;> by_cases b : (s).left≤1 <;>
    simp [Diagram.eval,choose,hit,b]
theorem visit_exact (clone) : (Plan.visit clone).spec r=t.visit clone := by
  unfold Contract.spec; rw [visit_choice]
  by_cases last : clone && (s).left≤1
  · simp [last,Diagram.eval,refuse,Plan.visit,visit,call,interpret]
  · cases hit : (s).current
    · simp [last,Diagram.eval,refuse,Plan.visit,visit,call,interpret,hit]
    · simp [last,Diagram.eval,success,Plan.visit,visit,call,interpret,hit,old t hit,tag t clone _ (after t hit)]
theorem skip_exact : Plan.skip.spec r=t.skip := rfl
theorem remove_exact : Plan.take.spec r=t.remove := by
  simp only [Plan.take,Contract.spec,Contract.answer,choose]
  cases hit : (s).current
  · simp [remove,call,hit,refuse,interpret,Diagram.eval]
  · simp [remove,call,hit,success,interpret,Diagram.eval,after t hit,old t hit]
theorem keep_exact : Plan.retain.spec r=t.keep := by
  simp only [Plan.retain,Contract.spec,Contract.answer,reused]
  cases hit : (s).current
  · simp [keep,call,hit,refuse,interpret,Diagram.eval]
  · simp [keep,call,hit,success,interpret,Diagram.eval,next t hit,old t hit]
theorem replace_exact : Plan.replace.spec r=t.replace := by
  simp only [Plan.replace,Contract.spec,Contract.answer,reused]
  cases hit : (s).current
  · simp [replace,call,hit,refuse,interpret,Diagram.eval]
  · simp [replace,call,hit,success,interpret,Diagram.eval,next t hit,old t hit]
theorem put_ready (h : (s).holes>0) (clone retry) : (Plan.put clone retry).spec r=t.put clone := by
  have yes : test (.edit Plan.set) := by change (Plan.set.result r).ok=true; rw [updated t h]; rfl
  have field := tag t clone _ (update t h)
  simp [Plan.put,Contract.spec,Contract.answer,Diagram.eval,yes,put,Nat.ne_of_gt h,call,success,interpret,field]
theorem put_exact (clone) : (Plan.put clone false).spec r=t.put clone := by
  by_cases h : (s).holes>0
  · exact put_ready t h ..
  · have zero : (s).holes=0 := by omega
    have no : test (.edit Plan.set)=false := by
      change (Mutation.Edit.refill.perform (s).value 0 t.item).ok=false
      simp [Scan.value,Mutation.Edit.perform,Core.Compaction.keep,Scan.cursor,zero,Mutation.keep]
    simp [Plan.put,Contract.spec,Contract.answer,Diagram.eval,no,put,zero,call,refuse,interpret]
theorem put_shape (clone) : Reachable.full (t.put clone) := by unfold put; split <;> rfl
theorem keep_shape : Reachable.full t.keep := by unfold keep; cases (s).current <;> rfl
theorem replace_shape : Reachable.full t.replace := by unfold replace; cases (s).current <;> rfl
end Task
end Compacting

end Vive.Core.Reference.Library.Collection
