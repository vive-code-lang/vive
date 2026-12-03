-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Balance
import Vive.Core.Reference.FrameOccupancy.Lifetime

/-! Extend the lifetime guarantee across a group. Earlier release
    records are durable, each remaining owner has a unique issued
    identity, and its required capacity is present at return. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Ownership (Asset Appends Valid)
variable {x : Input} {f : Dialogue.Method p dst}

private theorem calls (h : Lane.History (Lane.computes f) r flag xs t d) : Appends r.memory t.memory := by
  induction h with
  | nil => exact .same rfl rfl
  | @next r ok v m _ _ _ job _ ih =>
    have claim_ : Appends r.memory r.final := by
      rw [Claim.Request.final,if_pos job.claimed]; exact .same rfl rfl
    obtain ⟨_,_,run,_⟩ := job.work
    have work := Ownership.records Ownership.durable_closed (Provider.Execution.of_exec (host := ()) run)
    have written : Appends m (Lane.advance r ok v m).memory := .same rfl rfl
    exact ((claim_.trans work).trans written).trans ih

private theorem storage : Appends m (Reference.request policy m n).2 := by
  unfold Reference.request
  split <;> exact .same rfl rfl

theorem Outcome.logs (h : Outcome (Lane.computes f) x base clones flag stop mem k) : Appends x.memory mem := by
  have allocated : Appends x.memory x.allocate.2 := (show Appends x.memory x.provided from .same rfl rfl).trans storage
  cases h with
  | disabled _ | decline _ => exact .same rfl rfl
  | direct _ _ => exact storage
  | denied _ _ _ => exact allocated
  | complete _ _ _ trace _ => exact allocated.trans (calls trace)

theorem Linked.finalized (l : Linked source p q) (given : Supply l x oracle load)
    (valid : l.valid x.prepared) (initial : live x (load h) clones flag)
    (funds : Valid x.memory (fun a => a.frame x.args))
    (run : Returned p q oracle x h (.returned ok slots) mem k) :
    Valid mem (fun a => a.frame slots) ∧ Appends x.memory mem :=
  ⟨(l.balance given valid initial funds.capacity run).valid funds,(l.returns given valid initial run).logs⟩

end Vive.Core.Reference.Library.TaskGroup.Group
