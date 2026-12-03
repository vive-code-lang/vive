-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Plan
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Receipt

/-! After the group reply, the indexed result and the residual
    queue contribute complementary parts of the weighted
    sum. The only extra terms are the caller’s branch offset
    and the penalty for its observed final flag. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Interleaving.CallTree (cut projectedOracle Waiting boundary)
open Interleaving.Hosted (Driver)
variable {c : Config} {x : Request c} {d : Driver σ} {load : σ → Store} {h k : Store}

def Budgeted (x : Request c) (ran : Bool) (mem : Memory) :=
  if ran then Budget.Delivered c.size x.workers x.prior x.mem mem else Budget.Refused 3 x.mem mem

def Published (x : Request c) (stop : Machine.Stop) (mem : Memory) :=
  ∃ ran, Lane.ReturnsAs stop true (x.output ran) ∧ Budgeted x ran mem

def ResultOf (x : Request c) (stop : Machine.Stop) (mem : Memory) :=
  (Lane.ReturnsAs stop false x.args ∧ Budget.Refused 1 x.mem mem) ∨ Published x stop mem

variable {f : Methods src p} {l : Layout} (s : Submit c p q f l pc)
  (given : Ports p (projectedOracle d load) id j ty) (available : h.tokens x.key = none)

include given available in
theorem Submit.refused (end_ : Exec d load p q (s.visit.next false (received false)) (after x c.size x.prior)
      (opened h x.key x.prior) stop mem k) :
    Lane.ReturnsAs stop true (x.output false) ∧ mem = Request.release c x.mem ∧ k = h := by
  have step := s.decline.go queryDeclined True.intro rfl rfl end_
  exact s.drain.result given available step

include given available in
theorem Submit.success (kept : Range x true n)
    (end_ : Exec d load p q (s.visit.next true (received true)) (after x n (x.stopped true))
      (opened h x.key (x.stopped true)) stop mem k) :
    Lane.ReturnsAs stop true (x.output true) ∧ mem = Request.release c x.retired.mem ∧ k = h := by
  obtain ⟨sum_,balance,step⟩ := s.read.finish kept.fit kept.prior end_
  obtain ⟨vals,one,restore⟩ := s.drain.result (x := x.retired) given available step
  rw [show x.retired.subtotal n = x.subtotal n from rfl,balance] at vals
  exact ⟨vals,one,restore⟩

include s available in
theorem Submit.calls (bad : c.bad = f.linked.task.bad) (sup : Contract f x (projectedOracle d load))
    (wait : Waiting d load) (ok : x.init.1)
    (exec : Exec d load p q (l.submit pc) (building x.funded c.size) (opened h x.key x.prior) stop mem k) :
    Published x stop mem ∧ k = h := by
  let t := building x.funded c.size
  obtain ⟨saved,reply,_,sent,resume_⟩ := s.visit.receive (s := t) True.intro exec
  obtain ⟨n,kept,shape,host,proof⟩ := f.response (x := x.funded) bad (sup.move rfl) wait sent
  let y : Request c := {x with mem := reply.mem}
  let flag := x.stopped reply.ok
  let v := after y n flag
  have eq : (v.save saved).view.slots s.visit.call.pre.out = (t.save saved).view.slots s.visit.call.pre.out := by
    rw [s.before_]
    exact switch t reply.mem n flag
  have layout : Prefix ((v.save saved).view.slots (received reply.ok)) reply.slots := by
    rw [show (v.save saved).view.slots (received reply.ok) = x.funded.cells reply.ok n from exports x.funded reply.mem n reply.ok]
    exact shape
  have tail := resume_ v (received reply.ok) rfl rfl eq rfl layout
  rw [host] at tail
  change Exec d load p q (s.visit.next reply.ok (received reply.ok)) (after y n (y.stopped reply.ok))
    (opened h y.key (y.stopped reply.ok)) stop mem k at tail
  cases tag : reply.ok
  · rw [tag] at kept proof tail
    rw [kept.refused rfl] at tail
    obtain ⟨vals,rfl,restore⟩ := s.refused (x := y) (sup.ports 0) available tail
    exact ⟨⟨false,vals,Budget.declined ok proof.failure.2.2⟩,restore⟩
  · rw [tag] at kept proof tail
    have range_ : Range y true n := ⟨kept.fit,kept.prior,kept.refused⟩
    obtain ⟨vals,rfl,restore⟩ := s.success (x := y) (sup.ports 0) available range_ tail
    exact ⟨⟨true,vals,Budget.delivered ok proof rfl x.funded.length⟩,restore⟩

end Vive.Core.Reference.Library.TaskGroup.Aggregate
