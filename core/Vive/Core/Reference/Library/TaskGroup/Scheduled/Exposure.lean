-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Problem

/-! A bad queue observation in either worker remains
    visible in the merged journal. Up to the first such
    observation, both workers issue proper publications. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Claim (Request)
open Dialogue (Method)
open Dialogue.Scheduled (Exception)
open Interleaving.Hosted (Driver)
open Lane (Handles)
open Vive.Memory (Interleave)
variable {f : Method p dst} {id : Handles} {d : Driver σ}

theorem Honest.tail (h : Honest f (x::xs)) : Honest f xs := fun _ seen => h _ (.tail _ seen)
theorem Honest.head (h : Honest f (x::xs)) : Proper f x := h _ (.head _)

private theorem flip (order : Interleave xs ys (both : List Mark)) : Interleave ys xs both := by
  induction order with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

theorem Disrupted.merge (order : Interleave xs ys both) (left : Disrupted f id d xs)
    (right : Disrupted f id d ys ∨ Honest f ys) : Disrupted f id d both := by
  induction order with
  | nil => cases left
  | left _ ih =>
    cases left with
    | here problem => exact .here problem
    | next seen more => exact .next seen (ih more right)
  | right _ ih =>
    rcases right with bad|good
    · cases bad with
      | here problem => exact .here problem
      | next seen rest => exact .next seen (ih left (.inl rest))
    · exact .next good.head (ih left (.inr good.tail))

theorem Disrupted.merged (order : Interleave xs ys both) (left : Disrupted f id d xs ∨ P)
    (right : Disrupted f id d ys ∨ Q) (first : P → Honest f xs) (second : Q → Honest f ys) :
    Disrupted f id d both ∨ P ∧ Q := by
  rcases left with bad|ok
  · exact .inl (Disrupted.merge order bad (right.imp_right second))
  rcases right with bad|ok_
  · exact .inl (Disrupted.merge (flip order) bad (.inr (first ok)))
  · exact .inr ⟨ok,ok_⟩

def Detects (f : Method p dst) (id : Handles) (d : Driver σ) (e : Exception Mark) :=
  ∀ {xs} {P : Prop}, Disrupted f id d xs → e.result xs P

theorem Detects.start : Detects f id d (problematic f id d) := fun bad => .inl bad

theorem Detects.after (guard : Detects f id d e) (prefix_ : Honest f xs) : Detects f id d (e.after xs) := by
  intro log P bad
  have prior := guard (P := P) (bad.prepend prefix_)
  cases e <;> exact prior

theorem Detects.single (guard : Detects f id d e) (ok : Proper f x) : Detects f id d (e.after [x]) :=
  guard.after (by simpa [Honest] using ok)

end Vive.Core.Reference.Library.TaskGroup.Scheduled
