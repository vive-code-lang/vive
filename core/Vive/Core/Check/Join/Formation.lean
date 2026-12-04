-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Join.Parents
import Vive.Core.Check.Join.Calls
import Vive.Core.Typing.Positions.Assignments

/-! Every slot written by an issued operation satisfies the hypotheses
    of the production join, for either ordinary outcome. -/
namespace Vive.Core.Check.Join
open Typing
variable {g : Env} {i : Nat}

theorem Source.write (src : Source g) (hi : i < g.slots.size) (typed : OperandScope.Resolved g op)
    (write : (.write,i) ∈ (operands op).1) : Legal g i (writeState g op i) := by
  simp only [writeState,Id.run,pure,bind]
  repeat' first
    | exact src.child hi (src.parent typed write rfl)
    | exact src.publish hi (src.parent typed write (by assumption))
    | exact src.occupied hi
    | split

theorem Source.take (src : Source g) (hi : i < g.slots.size) : Legal g i (takeState g #[] op) := by
  unfold takeState
  split
  · exact src.vacant hi
  exact ⟨(src.vacant hi).bound,(src.vacant hi).forget,by intros; contradiction⟩

theorem Source.produces (src : Source g) (typed : OperandScope.Resolved g op) : Produces g op := by
  rintro side ⟨i,v⟩ mem hi
  have name : g.slots[i]! = g.slot i := by simp [Env.slot,getElem!_def,hi]
  change Mergeable g.slots[i]! _ v
  rw [name]
  cases Assignment.of_update mem with
  | called arg made =>
    rcases typed with types | pending
    · exact src.capture types hi arg made
    contradiction
  | cleanup | clear => exact src.vacant hi
  | write w => exact src.write hi typed w
  | take => exact src.take hi

end Vive.Core.Check.Join
