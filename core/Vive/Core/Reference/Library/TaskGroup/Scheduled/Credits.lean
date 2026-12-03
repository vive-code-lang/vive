-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Tree

/-! A lane carries a guard between lock and unlock, and one
    ticket from reservation to publication. Each child share
    has a corresponding retirement. List permutation allows
    independent lanes to use their own credits in any order. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Claim (Request)
open Dialogue (Method)
open Lane (Handles)
open Vive.Memory (Interleave)
variable {f : Method p dst} {id : Handles} {policy : RunPolicy} {pool : Nat}

inductive Credit where
  | locked (r : Request)
  | checked (r : Request) (w : UInt64)
  | rejected (r : Request)
  | reserved (r : Request)
  | working (r : Request)
  | signalled (r : Request)
  | stopped
  | share
  | pair

inductive Move (f : Method p dst) (id : Handles) (policy : RunPolicy) (pool : Nat) :
    List Credit → Mark → List Credit → Prop where
  | acquire : Move f id policy pool [] (.acquired id.queue r.original) [.locked r]
  | read : Move f id policy pool [.locked r] (.atomic (.load id.token w)) [.checked r w]
  | cancel (set_ : w ≠ 0) : Move f id policy pool [.checked r w] (.returned id.queue r.original) [.stopped]
  | empty (no : r.more = false) : Move f id policy pool [.checked r 0] (.returned id.queue r.original) [.stopped]
  | refuse (more : r.more) : Move f id policy pool [.checked r 0] (.claim pool r.index false) [.rejected r]
  | denied : Move f id policy pool [.rejected r] (.returned id.queue r.original) [.stopped]
  | accept (more : r.more) : Move f id policy pool [.checked r 0] (.claim pool r.index true) [.reserved r]
  | unlock : Move f id policy pool [.reserved r] (.returned id.queue r.rest) [.working r]
  | signal : Move f id policy pool [.working r] (.atomic (.set id.token)) [.signalled r]
  | success (task : Computed f policy r.item true v) :
    Move f id policy pool [.working r] (.fill pool r.index (Lane.outcome true v)) []
  | failure (task : Computed f policy r.item false v) :
    Move f id policy pool [.signalled r] (.fill pool r.index (Lane.outcome false v)) []
  | share : Move f id policy pool [] (.retain id.queue) [.share]
  | clone : Move f id policy pool [.share] (.atomic (.cloned id.token)) [.pair]
  | retire : Move f id policy pool [.pair] (.atomic (.released id.token)) [.share]
  | release : Move f id policy pool [.share] (.release id.queue) []

abbrev Ledger := List Credit

inductive Changes (act : Ledger → Mark → Ledger → Prop) : Ledger → List Mark → Ledger → Prop where
  | nil (done_ : a.Perm b) : Changes act a [] b
  | step (uses : a.Perm (need ++ rest)) (move : act need x give) (tail : Changes act (give ++ rest) xs b) :
    Changes act a (x::xs) b

theorem Changes.before (run : Changes act b xs c) (perm : a.Perm b) : Changes act a xs c := by
  cases run with
  | nil h => exact .nil (perm.trans h)
  | step uses move tail => exact .step (perm.trans uses) move tail

theorem Changes.append (one : Changes act a xs b) (two : Changes act b ys c) : Changes act a (xs ++ ys) c := by
  induction one with
  | nil perm => exact two.before perm
  | step uses move tail ih => exact .step uses move (ih two)

theorem Changes.interleave (order : Interleave xs ys log) (one : Changes act a xs b) (two : Changes act c ys d) :
    Changes act (a ++ c) log (b ++ d) := by
  induction order generalizing a c with
  | nil => cases one with | nil first => cases two with | nil second => exact .nil (first.append second)
  | left rest ih =>
    cases one with
    | step uses move tail =>
      have pre := uses.append_right c
      rw [List.append_assoc] at pre
      exact .step pre move (by simpa only [List.append_assoc] using ih tail two)
  | right rest ih =>
    cases two with
    | step uses move tail =>
      have pre := List.perm_append_comm (l₁ := a) (l₂ := c) |>.trans (uses.append_right a)
      rw [List.append_assoc] at pre
      refine .step pre move ((ih one tail).before ?_)
      rw [← List.append_assoc]
      exact List.perm_append_comm

end Vive.Core.Reference.Library.TaskGroup.Scheduled
