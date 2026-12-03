-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Layout

/-! At a checked landing, reinterpret each symbolic output
    as the next loop’s input. No condition is needed on
    the carried private slots. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

variable {c : Config} {x : Request c} {h : Head} {l : Layout}

def Request.retired (x : Request c) : Request c := {x with mem := Request.release c x.mem}

local macro "fields" : tactic => `(tactic|
  simp only [Head.build,Head.make,Head.read,Head.items,Head.at,Layout.submit,Layout.query,Layout.pick,
    Layout.drain,Layout.remove,Layout.model,Adapter.Env.put,Adapter.Env.privateSlots,true_and])
local macro "land" : tactic => `(tactic| (intro old saved; fields <;> rfl))

theorem fillZero : Represents (h.make c (num 0) (o .empty)) (building x) (h.build c) (building x.funded) := by land
theorem fillStep : Represents (h.make c (w .next) (o .inserted)) (building x i) (h.build c) (building x (i+1)) := by land

theorem filled : Represents (l.submit pc) (building x c.size) (l.submit pc) (building x c.size) := by land

theorem enterRead : Represents (h.items c (w .kept) (opening x.prior) (o .full)) (after x k flag)
    (h.read c) (collecting x k flag k (x.starting k)) := by
  unfold opening Request.starting
  cases x.prior <;> land

theorem nextRead : Represents (h.items c (w .next) (w .plus) (o .taken)) (collecting x k flag i a)
    (h.read c) (collecting x k flag (i+1) (a+x.weight i)) := by land

theorem queryReady : Represents (l.query pc) (collecting x k flag c.size a)
    (l.query pc) (collecting x.retired k flag c.size a) := by land

theorem queryDeclined : Represents (l.pick pc (num c.offset)) (after x k flag)
    (l.query pc) (collecting x k flag c.size c.offset) := by land

theorem queried : Represents (l.remove pc (w .raised) (o .rest)) (collecting x k flag c.size a)
    (l.drain pc) (collecting x k flag k (a+Request.bonus c flag)) := by land

theorem drainStep : Represents (l.remove pc (w .more) (o .popped)) (collecting x k flag (i+1) a)
    (l.drain pc) (collecting x k flag i (a+x.weight i)) := by land

theorem switch {saved : Slots} (v : State c) (m : Memory) (k : Nat) (flag : Bool) :
    let x : Request c := {v.x with mem := m}
    ((after x k flag).save saved).view.slots (l.submit pc).slots =
      ((building v.x c.size).save saved).view.slots (l.submit pc).slots := by
  dsimp only; fields <;> rfl

end Vive.Core.Reference.Library.TaskGroup.Aggregate
