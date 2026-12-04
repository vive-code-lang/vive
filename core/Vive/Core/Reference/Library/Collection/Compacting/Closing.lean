-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.Advance

/-! Finishing publishes the retained prefix and every unvisited
    resident. The final seeded replacement returns the displaced
    value or recovers the unused seed from an empty interval. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

namespace Task
open Adapter (Diagram)
variable (t : Task)
local notation "s" => (t.scan)
local notation "r" => (t.env)
local notation "test" => (Question.test r)
theorem cost (clone : Bool) : charge (Plan.close clone) r=(s).size := by
  have h : cursor? ((Plan.close clone).answer r)=some Plan.cur := by cases clone <;> rfl
  rw [charge,h]; exact (complete t _ (cursor t)).2
theorem close_exact (clone) : spec (Plan.close clone) r=t.close clone := by
  have v := (complete t _ (cursor t)).1
  simp only [spec,Costed.spec,cost]
  cases clone <;> simp [Contract.spec,Contract.answer,Plan.close,success,Diagram.eval,close,call,interpret,v]
theorem close_shape (clone) : Reachable.full (t.close clone) := by cases clone <;> rfl

private def empty := success [none,ready Plan.cur,Plan.seed]
private def one := success [none,ready (Plan.later Plan.seed).revised,Plan.old]
private def miss := refuse Plan.last.input
private theorem chosen : Plan.last.answer r=(if (s).left>1 then miss else if (s).current.isSome then one else empty).eval test := by
  unfold Contract.answer Plan.last
  cases h : (s).current
  · simp [Diagram.eval,(s).empty h,empty]
  · have nz := Nat.ne_of_gt ((s).live h)
    by_cases le : (s).left≤1
    · simp [Diagram.eval,le,Nat.not_lt.mpr le,nz,reused,h,one]
    · simp [Diagram.eval,le,Nat.lt_of_not_ge le,miss,Plan.last]
theorem last_shape : Reachable.full t.last := by unfold last; split <;> first | rfl | split <;> rfl
private theorem paid :
    charge Plan.last r=if (s).left>1 then 0 else if (s).current.isSome then ((s).drop.put t.seed).size else (s).size := by
  unfold charge; rw [chosen]
  split
  · rfl
  cases hit : (s).current
  · exact (complete t _ (cursor t)).2
  · exact (complete t _ (source t hit Plan.seed)).2
theorem last_exact : spec Plan.last r=t.last := by
  simp only [spec,Costed.spec,Contract.spec,chosen,paid]
  by_cases h : (s).left>1
  · simp [last,call,h,miss,refuse,Diagram.eval,Plan.last,interpret]
  cases hit : (s).current
  · have eq := (complete t _ (cursor t)).1
    simp [last,call,h,hit,empty,success,Diagram.eval,eq,Plan.last,interpret]
  · have eq := (complete t _ (source t hit Plan.seed)).1
    simp [last,call,h,hit,one,success,Diagram.eval,eq,Plan.last,interpret,old t hit]
end Task
end Compacting

end Vive.Core.Reference.Library.Collection
