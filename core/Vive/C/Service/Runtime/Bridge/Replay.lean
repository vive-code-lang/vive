-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Bridge.Send
import Vive.C.Service.Runtime.Bridge.Receive
import Vive.C.Service.Runtime.Bridge.Prefix
import Vive.C.Service.Runtime.Channel.History
import Vive.C.Service.Runtime.Publication.History

/-!
# Replaying a linearized runtime event in a worker frame

The event's input matches the active frame when its mutex is
acquired. The monitor history supplies the receive bound. A
normal send supplies its own receipt allocation premise.
-/
namespace Vive.C.Service.Runtime

namespace Bridge
open Vive.Runtime.Service (RunOptions)
variable (cert : Certificate files true) {a : Body.Active} {cfg : RunOptions}

open Mutex (Trace Event)

private theorem room (valid : Queue.Valid f.queue) (run : Channel.send true f = .ok out)
    (enabled : f.queue.rx && f.args.io && !f.queue.full) : f.queue.journal.room f.args.alloc := by
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at enabled
  by_cases ok : f.queue.journal.room f.args.alloc
  · exact ok
  · have no := Journal.exhausted valid.journal ok f.args.word
    simp [Channel.send,enabled.1.1,enabled.1.2,enabled.2,no,bind,Except.bind,pure,Except.pure] at run

def replay (e : Event) (a : Body.Active) (dst : Option Nat) (yes no : String) :=
  e.answer.toOption.bind (resume a e.call.method.monitor dst yes no)

private theorem received {e : Event} (event : e.valid files true mon)
    (op : e.call.method = method) (input : e.call.input = raw a args hidden_) :
    replay e a dst y n = action files method a args hidden_ dst y n := by
  unfold action replay
  rw [←op,←input,event.2]
  rfl

include cert in
theorem sent (trace : Trace files true .channel lanes (.vacant q) es t) (proper : Queue.Valid q) (mem : e ∈ es)
    (op : e.call.method = .send) (input : e.call.input = raw a (sendArgs wait cfg.channelIO alloc value) h)
    (word : Body.eval a.frame a.world term = some value) (normal : e.answer = .ok out) :
    replay e a none y n = (Body.react a y n (.send wait term)).run cfg := by
  have event := (trace.serial trivial).1.issued mem
  have valid := (Channel.history cert trace proper).2 e mem
  have run := trace.operation cert mem
  rw [op,normal,input] at run
  rw [input] at valid
  rw [received event op input]
  apply send cert word
  exact fun ok => ⟨valid.journal,room valid run ok⟩

include cert in
theorem consumed (trace : Trace files true .channel lanes (.vacant q) es t) (proper : Queue.Valid q) (mem : e ∈ es)
    (op : e.call.method = .recv) (input : e.call.input = raw a (recvArgs wait cfg.channelIO dst) h) :
    replay e a dst y n = (Body.react a y n (.receive wait dst)).run cfg := by
  have event := (trace.serial trivial).1.issued mem
  have valid := (Channel.history cert trace proper).2 e mem
  rw [input] at valid
  rw [received event op input]
  exact recv cert valid.fits

include cert in
theorem published (trace : Trace files true .publication lanes (.vacant pub) es t) (mem : e ∈ es)
    (op : e.call.method = .publish) (input : e.call.input = raw a {decimal := v} h) :
    replay e a none y n = (Body.react a y n (.publish v)).run cfg := by
  rw [received ((trace.serial trivial).1.issued mem) op input]
  exact publish cert

include cert in
theorem acquired (trace : Trace files true .publication lanes (.vacant pub) es t) (mem : e ∈ es)
    (op : e.call.method = .acquire) (input : e.call.input = raw a {} h) :
    replay e a none y n = (Body.react a y n .acquire).run cfg := by
  rw [received ((trace.serial trivial).1.issued mem) op input]
  exact acquire cert

end Bridge

end Vive.C.Service.Runtime
