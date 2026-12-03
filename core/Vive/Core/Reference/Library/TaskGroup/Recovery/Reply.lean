-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Recovery.Spec

/-! A checked release or close issues exactly one native request.
    Identify its exact arguments, output slots and postcondition
    on the other entries in the host. -/
namespace Vive.Core.Reference.Library.TaskGroup.Recovery

open SharedCell (Available Transport)
open Provider (Oracle recording Invocation)
open Dialogue (Exchange emitted visible)
open Lane (ReturnsAs)
variable {s : Scope} {oracle : Oracle σ} {load : σ → Store} {op : SharedCell.Operation}

def rawArgs (s : Scope) (op : SharedCell.Operation) := op.raw s.id.queue (.word 0) false

def answer (s : Scope) (op : SharedCell.Operation) (jobs : Value) (ok : Bool) (m : Memory) :=
  Effect.mk ok (op.raw s.id.queue jobs ok) m

def event (s : Scope) (op : SharedCell.Operation) (jobs : Value) (ok : Bool) : Exchange :=
  ⟨.external op.symbol,rawArgs s op,ok,op.raw s.id.queue jobs ok⟩

def Sent (s : Scope) (oracle : Oracle σ) (op : SharedCell.Operation) (jobs : Value) (ok : Bool)
    (m : Memory) (h k : σ × List Exchange) :=
  oracle (.external op.symbol) (rawArgs s op) m h.1 (answer s op jobs ok m) k.1 ∧
    k.2 = h.2 ++ [event s op jobs ok]

private theorem once {f : SharedCell.Edit.Endpoint p dst op} (port : Ports p oracle load s.id.queue s.element)
    (retry : op.retry = false) (ty : op.route f.binding.element = op.route s.element)
    (start : Available op (load h.1).bank s.id.queue)
    (run : Invocation p policy (recording oracle emitted) f.proc (op.args s.id.queue (.word 0)) m h stop mem k) :
    ∃ item ok, Sent s oracle op item ok m h k ∧
      op.change f.binding.element s.id.queue item ok (load h.1).bank (load k.1).bank ∧
      visible f.proc.decl.args.length stop = op.outcome s.id.queue item ok ∧
      mem = (if op = .close ∧ ok then SharedCell.dispose m else m) := by
  have law := port.cell f.binding ty (.word 0)
  simp only [Invocation,f.ordinary] at run
  obtain ⟨n,out,t,log,move,tag,after⟩ :=
    (SharedCell.Binding.recorded (xs := h.2) (k := k.1) (trace := k.2) law.staged start).mp ⟨_,run,rfl⟩
  have given := (SharedCell.Supply.transition law.staged start t).1
  have same := law.preserves op.unborrowed t
  have raw := t
  unfold SharedCell.Operation.attempt at raw
  rw [retry] at raw
  obtain ⟨rfl,issued⟩ := raw.once
  let v := op.receive (.word 0) out
  have eq : out = answer s op v out.ok m := by
    cases out
    unfold answer
    congr
  refine ⟨v,out.ok,⟨?_,?_⟩,move,tag,?_⟩
  · rw [← eq]; exact issued
  · rw [log]; simp only [Transfer.transcript,List.replicate_zero,List.nil_append]
    rw [show out.slots = op.raw s.id.queue v out.ok from given]; rfl
  · simp [after,SharedCell.Operation.memory,same]

variable (l : Linked p q) (port : Ports p oracle load s.id.queue s.element)
include port

theorem Linked.dropped (before : s.lent.ready load jobs flag h.1)
    (run : Invocation p policy (recording oracle emitted) l.release.proc (alone (share s)) m h stop mem k) :
    ∃ ok, Sent s oracle .release jobs ok m h k ∧ ReturnsAs stop true gone ∧ s.ready load jobs flag k.1 ∧ mem = m := by
  obtain ⟨_,ok,sent,_⟩ := once (f := l.release) port rfl rfl (fun no => by cases no) run
  have actual := l.release.toMethod.invocation.mpr run.forgetLog
  exact ⟨ok,sent,port.release l.release before actual⟩

theorem Linked.closed (ty : l.element = s.element) (before : s.ready load jobs flag h.1)
    (run : Invocation p policy (recording oracle emitted) l.close.proc (raw (share s)) m h stop mem k) :
    ∃ ok, Sent s oracle .close jobs ok m h k ∧ ReturnsAs stop ok (restored s jobs ok) ∧
      (if ok then load k.1 = s.state .closed flag ∧ mem = SharedCell.dispose m else load k.1 = load h.1 ∧ mem = m) := by
  unfold Scope.ready at before
  have ready : (load h.1).bank s.id.queue = .ready s.element (SharedCell.full jobs) := by
    simp [before,Scope.state,Provider.Shared.install]
  obtain ⟨item,ok,sent,change_,tag,mem⟩ := once (f := l.close) port rfl (by rw [show l.close.binding.element = _ from ty])
    (fun _ => resident ready) run
  obtain ⟨count,tokens⟩ := port.count .close _ (.word 0) _ _ _ _ sent.1
  rw [← l.close.binding.body.arity ok] at tag
  cases ok
  · exact ⟨false,sent,SharedCell.reveal tag,Store.ext change_ count tokens,mem⟩
  · obtain ⟨start,final⟩ := change_
    rw [ready] at start
    have eq := payload_eq (Provider.Shared.Cell.ready.inj start).2
    subst item
    simp only [before,Scope.state,install_twice] at final count tokens
    exact ⟨true,sent,SharedCell.reveal tag,Store.ext final count tokens,mem⟩

end Vive.Core.Reference.Library.TaskGroup.Recovery
