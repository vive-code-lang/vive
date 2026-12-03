-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Inspect
import Vive.Core.Reference.Library.TaskGroup.Budget

/-! Apply the preserving-task proof to the submitted queue.
    Its reply fixes the flag and determines a split index.
    A prior signal or a refusal keeps the full prefix. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Interleaving.CallTree (cut projectedOracle Waiting boundary)
open Interleaving.Hosted (Driver)
variable {c : Config} {x : Request c} {d : Driver σ} {load : σ → Store} {h k : Store}
open Scheduled.Public (Report)
variable (f : Methods src p)

abbrev Contract (f : Methods src p) (x : Request c) := Scheduled.Public.Contract f.linked.group_.methods x.group

theorem Contract.move {f : Methods src p} {y : Request c} {r : Provider.Oracle Store}
    (sup : Contract f x r) (same : y.group.buffer = x.group.buffer) : Contract f y r :=
  sup.rebind same

def Request.cells (x : Request c) (tag : Bool) (i : Nat) :=
  x.group.finish (x.buffer i) (if tag then some (x.table i) else none)

theorem exports (x : Request c) (m : Memory) (n : Nat) (tag : Bool) :
    let y : Request c := {x with mem := m}
    ((after y n flag).save saved).view.slots (received tag) = x.cells tag n := by cases tag <;> rfl

private theorem raised (x : Request c) : Group.signaled x.group (opened h x.key b) 0 flag = opened h x.key flag :=
  Store.ext rfl rfl put_twice

structure Range (x : Request c) (ran : Bool) (n : Nat) : Prop where
  fit : n ≤ c.size
  prior : x.prior = true → n = c.size
  refused : ran = false → n = c.size

theorem Methods.response (bad : c.bad = f.linked.task.bad)
    (sup : Contract f x (projectedOracle d load)) (wait : Waiting d load)
    (sent : cut d load p x.policy (.external f.submit.name) x.group.args x.mem (opened h x.key x.prior) reply k) :
    ∃ n, Range x reply.ok n ∧ Prefix (x.cells reply.ok n) reply.slots ∧
      k = opened h x.key (x.stopped reply.ok) ∧
      Report f.linked.group_.methods x.group (opened h x.key x.prior) 0 x.prior (.returned reply.ok (x.cells reply.ok n)) reply.mem k := by
  have live_ : Group.live x.group (opened h x.key x.prior) 0 x.prior := opened_live
  have use_ := sup.service (f.linked.valid x.shape) wait
  have got := (Interleaving.CallTree.cut_at f.submit.found f.ordinary).mp sent
  obtain ⟨vals,prefix_,stmt⟩ := f.linked.group_.plan.called use_ live_ got
  cases tag : reply.ok
  · rw [tag] at stmt
    obtain ⟨rfl,kept,_⟩ := stmt.failure
    exact ⟨c.size,⟨Nat.le_refl _,fun _ => rfl,fun _ => rfl⟩,prefix_,kept,stmt⟩
  · rw [tag] at stmt
    obtain ⟨n,portion,values,kept⟩ := f.linked.task.group x.shape (stmt.success live_)
    rw [←bad] at portion values kept
    have fit : n ≤ c.size := by simpa using portion.size
    rw [x.arrays fit] at values
    rw [values] at prefix_ stmt
    exact ⟨n,⟨fit,fun up => (portion.idle up).trans x.initial_size,by simp⟩,prefix_,kept.trans (raised x),stmt⟩

end Vive.Core.Reference.Library.TaskGroup.Aggregate
