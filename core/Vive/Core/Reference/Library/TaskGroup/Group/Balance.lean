-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Charge

/-! Conservation of each owned identity, charged element and
    host handle across a complete task group. The accounting
    includes allocations and disposals inside the actual callback. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Ownership (Asset Balance)
open Lane (Accepts computes suitable)
variable {x : Input} {f : Dialogue.Method p dst}

theorem Outcome.balance (w : Lane.Worker prog f) (valid : Accepts (suitable f) x.prepared)
    (funds : Asset.capacity.frame x.args ≤ x.memory.held)
    (run : Outcome (computes f) x base clones flag (.returned ok slots) mem k) :
    Balance (fun a => a.frame x.args) x.memory (fun a => a.frame slots) mem := by
  cases ok with
  | false =>
    obtain ⟨rfl,_,n,_,rfl⟩ := run.failure
    exact ⟨Nat.le_refl _,fun a => by cases a <;> rfl⟩
  | true =>
    generalize eq : Machine.Stop.returned true slots = stop at run
    cases run with
    | disabled _ | decline _ | denied _ _ _ => cases eq
    | direct _ _ =>
      obtain ⟨ok,rfl⟩ := Machine.Stop.returned.inj eq
      exact directBalance ok.symm
    | complete _ _ ok trace _ =>
      obtain ⟨_,rfl⟩ := Machine.Stop.returned.inj eq
      have pre := initialBalance ok
      have work := accounted w trace valid (pre.funded funds)
      have done_ := pre.trans work
      exact done_.trans (returnedBalance (done_.funded funds))

theorem Linked.balance (l : Linked source p q) (given : Supply l x oracle load)
    (valid : l.valid x.prepared) (initial : live x (load h) clones flag)
    (funds : Asset.capacity.frame x.args ≤ x.memory.held)
    (run : Returned p q oracle x h (.returned ok slots) mem k) :
    Balance (fun a => a.frame x.args) x.memory (fun a => a.frame slots) mem :=
  (l.returns given valid initial run).balance l.dispatch.lane.worker valid funds

end Vive.Core.Reference.Library.TaskGroup.Group
