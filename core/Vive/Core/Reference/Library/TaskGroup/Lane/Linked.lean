-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.Positions
import Vive.Core.Reference.Library.TaskGroup.Lane.Worker
import Vive.Core.Reference.Library.TaskGroup.Cell
import Vive.Core.Reference.Library.TaskGroup.Token

/-! Resolve the queue, token, claim and task methods of a selected
    lane. Its completed run carries a journal of actual pure
    callback executions and a precise postcondition on the host. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open Claim (Request)
open Provider (Oracle Execution)
open Dialogue (Method Target)
open SharedCell.Edit (Endpoint endpoint?)
variable {oracle : Oracle σ} {load : σ → Store} {s : Scope} {dst : Target}

structure Claimer (p : Checked) (dst : Target) extends Method p dst where
  ordinary : proc.decl.nativeLeaf = none
  cert : Claim.Certificate p proc

def claimer? (p : Checked) (dst : Target) : Option (Claimer p dst) := do
  let f ← Dialogue.method? p dst
  let c ← Claim.certify? p f.proc
  if h : f.proc.decl.nativeLeaf.isNone then some ⟨f,by simpa using h,c⟩ else none

theorem Claimer.effect (f : Claimer p dst) (r : Request)
    (run : dst.invoke p r.policy oracle r.args r.memory h stop mem k) :
    ReturnsAs stop r.ok r.outputs ∧ mem = r.final ∧ k = h := by
  rw [f.toMethod.execution f.ordinary] at run
  obtain ⟨_,slots,ran,seen⟩ := f.cert.exec r
  obtain ⟨rfl,rfl,rfl⟩ := (Execution.ordinary_iff ran).mp run
  exact ⟨⟨_,rfl,seen⟩,rfl,rfl⟩

structure Linked (source : Program) (p : Checked) (q : CheckedProc) where
  loop : Certificate p q
  lock : Endpoint p loop.bindings.lock (.lock true)
  check : Atomic p loop.bindings.check .check
  claim : Claimer p loop.bindings.claim
  unlock : Endpoint p loop.bindings.unlock .unlock
  method : Method p loop.bindings.work
  worker : Worker source method
  request : Atomic p loop.bindings.request .request
  same : unlock.binding.element = lock.binding.element

def link? (source : Program) (p : Checked) (q : CheckedProc) : Option (Linked source p q) := do
  let loop ← certify? p q
  let lock ← endpoint? p loop.bindings.lock (.lock true)
  let check ← atomic? p loop.bindings.check .check
  let claim ← claimer? p loop.bindings.claim
  let unlock ← endpoint? p loop.bindings.unlock .unlock
  let method ← Dialogue.method? p loop.bindings.work
  let worker ← worker? source method
  let request ← atomic? p loop.bindings.request .request
  if h : unlock.binding.element = lock.binding.element then
    return ⟨loop,lock,check,claim,unlock,method,worker,request,h⟩
  none

def Linked.element (l : Linked source p q) := l.lock.binding.element

def Linked.services (l : Linked source p q) (ports : Ports p oracle load s.id.queue s.element)
    (ty : l.element = s.element) :
    Services l.loop.bindings p oracle s.id (s.ready load) (computes l.method) where
  valid := suitable l.method
  busy := s.busy load
  lock := ports.lock l.lock ty
  check at_ run := l.check.check ports at_ run
  claim r _ _ _ _ run := l.claim.effect r run
  unlock := ports.unlock l.unlock (l.same.trans ty)
  work := l.worker.effect
  request at_ run := l.request.request ports at_ run

theorem Linked.history {r : Request} (l : Linked source p q) (ports : Ports p oracle load s.id.queue s.element)
    (ty : l.element = s.element) (valid : Accepts (suitable l.method) r) (ready : s.ready load r.original flag h)
    (run : Execution p r.policy oracle (Machine.frame q (s.id.args r.pool)) [] r.memory h stop mem k) :
    ∃ xs t done_, History (computes l.method) r flag xs t done_ ∧ ended t done_ ∧
      s.ready load t.original done_ k ∧ mem = t.memory ∧ stop = .returned true (entrySlots q (s.id.args r.pool)) :=
  l.loop.history (l.services ports ty) valid ready run

end Vive.Core.Reference.Library.TaskGroup.Lane
