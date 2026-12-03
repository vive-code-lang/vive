-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Recovery.Close

/-! Replay a supplied native response through its actual checked
    wrapper. The resulting host journal fixes the response tag
    even when the provider admits other outcomes. -/
namespace Vive.Core.Reference.Library.TaskGroup.Recovery

open Provider (Execution Invocation recording)
open Dialogue (Exchange emitted)
variable {s : Scope} {oracle : Provider.Oracle σ} {load : σ → Store} {op : SharedCell.Operation}
  {h k : σ × List Exchange}

theorem Sent.same (a : Sent s oracle op jobs ok m h k) (b : Sent s oracle op jobs v m h k) : ok = v := by
  have eq := a.2.symm.trans b.2
  have e : event s op jobs ok = event s op jobs v := by simpa using eq
  exact congrArg Exchange.ok e

theorem Sent.run {f : SharedCell.Edit.Endpoint p dst op} (port : Ports p oracle load s.id.queue s.element)
    (retry : op.retry = false) (ty : op.route f.binding.element = op.route s.element)
    (start : SharedCell.Available op (load h.1).bank s.id.queue) (t : Sent s oracle op jobs ok m h k) :
    ∃ stop mem, Invocation p policy (recording oracle emitted) f.proc (op.args s.id.queue (.word 0)) m h stop mem k := by
  let out := answer s op jobs ok m
  have law := (port.cell f.binding ty (.word 0)).staged
  have calls : op.attempt oracle s.id.queue (.word 0) m h.1 0 out k.1 :=
    .stop t.1 (by rw [retry]; simp)
  have change_ := (SharedCell.Supply.transition law start calls).2
  have returned : SharedCell.Returned p f.proc op (recording oracle emitted) policy s.id.queue (.word 0) m h
      (op.outcome s.id.queue (op.receive (.word 0) out) out.ok) (op.memory out) k :=
    (SharedCell.Binding.recorded (xs := h.2) (k := k.1) (trace := k.2) law start).mpr ⟨_,out,calls,t.2,change_,rfl,rfl⟩
  obtain ⟨_,ran,_⟩ := returned
  simp only [Invocation,f.ordinary]
  exact ⟨_,_,ran⟩

variable (l : Linked p q) (port : Ports p oracle load s.id.queue s.element) (ty : l.element = s.element)
include port ty

theorem Linked.receive (before : s.ready load jobs flag h.1) (t : Sent s oracle .close jobs ok m h k) :
    ∃ slots mem, Invocation p policy (recording oracle emitted) l.close.proc (raw (share s)) m h (.returned ok slots) mem k ∧
      Prefix (restored s jobs ok) slots ∧
      (if ok then load k.1 = s.state .closed flag ∧ mem = SharedCell.dispose m else load k.1 = load h.1 ∧ mem = m) := by
  have old : (load h.1).bank s.id.queue = .ready s.element (SharedCell.full jobs) := by
    unfold Scope.ready at before
    simp [before,Scope.state,Provider.Shared.install]
  obtain ⟨stop,mem,call⟩ := t.run (policy := policy) (f := l.close) port rfl
    (by rw [show l.close.binding.element = _ from ty]) (fun _ => resident old)
  obtain ⟨tag,reply,⟨slots,rfl,got⟩,after⟩ := l.closed port ty before call
  cases t.same reply
  exact ⟨slots,mem,call,got,after⟩

theorem Linked.pending
    (answer_ : oracle (.external SharedCell.Operation.close.symbol) (rawArgs s .close) m state out next)
    (no : out.ok = false) : out = answer s .close jobs false m := by
  have law := port.cell l.close.binding (by rw [show l.close.binding.element = _ from ty]) (.word 0)
  have mem := law.memory SharedCell.Operation.close.unborrowed answer_
  have valid : SharedCell.Operation.close.filled out := fun _ _ h => by simp [no] at h
  have slots := SharedCell.responds l.close.binding.profile (law.staged.publish _ _ _ _ answer_) valid
  unfold SharedCell.Operation.responds at slots
  rw [no] at slots
  cases out; unfold answer; congr

end Vive.Core.Reference.Library.TaskGroup.Recovery
