-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Messages.Ledger
import Vive.C.Service.Runtime.Channel.Receipts
import Vive.C.Service.Runtime.Format.Emit

/-!
# Payloads and closure in a worker FIFO report

The sent list contains exactly the successful inputs and the
received list exactly the successful outputs. At receiver closure
the remaining suffix contains at most one undelivered word.
-/
namespace Vive.C.Service.Body.Scheduling.Messages

open Runtime (Queue)
open Runtime.Mutex (Event)
open Runtime.Channel (wrote took)

def sent (es : List (Option Event)) := (invoked es).filterMap wrote

def received (es : List (Option Event)) := (invoked es).filterMap took

def unconsumed (es : List (Option Event)) := (sent es).drop (received es).length

def expected (es : List (Option Event)) (rx : Bool) : ChannelReport :=
  ⟨sent es,received es,if rx then [] else unconsumed es⟩

structure Payloads (es : List (Option Event)) (q : Queue) : Prop where
  live : q.Valid
  inputs : q.journal.sent = sent es
  outputs : q.journal.sent.take q.received = received es

theorem Ledger.payloads (log : Ledger files true (initial input) es q) (h : Runtime.Certificate files true) :
    Payloads es q := by
  have v : (initial input).Valid := Queue.initially _ _
  have history : Runtime.Mutex.History files true .channel (initial input) (invoked es) q := log.1
  obtain ⟨last,_⟩ := history.through (Runtime.Channel.preserve h) v
  obtain ⟨src,dst⟩ := Runtime.Channel.appended h history v
  exact ⟨last,src,dst⟩

theorem Payloads.count (p : Payloads es q) : (received es).length = q.received := by
  rw [←p.outputs,List.length_take,Nat.min_eq_left p.live.used]

theorem Payloads.prefix_ (p : Payloads es q) : received es ++ unconsumed es = sent es := by
  unfold unconsumed
  rw [p.count,←p.inputs,←p.outputs,List.take_append_drop]

theorem Payloads.one (p : Payloads es q) : (unconsumed es).length ≤ 1 := by
  have limit := p.live.capacity
  simp only [unconsumed,List.length_drop,p.count,←p.inputs]
  omega

theorem Payloads.pending (p : Payloads es q) (active : q.rx) : unconsumed es = q.packet := by
  rw [unconsumed,p.count,←p.inputs,p.live.suffix active]

theorem Payloads.report (p : Payloads es (view w)) :
    w.libraries.fifo.report = .ok (expected es w.libraries.fifo.rx) := by
  have used : w.libraries.fifo.received ≤ w.libraries.fifo.sent.length := p.live.used
  have src : w.libraries.fifo.sent = sent es := p.inputs
  have dst : w.libraries.fifo.sent.take w.libraries.fifo.received = received es := p.outputs
  have count : (received es).length = w.libraries.fifo.received := p.count
  unfold FIFO.report
  simp only [show ¬w.libraries.fifo.received > w.libraries.fifo.sent.length by omega,if_false]
  unfold expected unconsumed
  rw [count,←src,←dst]
  rfl

theorem Payloads.header (p : Payloads es q) (h : Runtime.Certificate files true) :
    Runtime.Format.channel files q = some (expected es q.rx) := by
  rw [Runtime.Format.values h _ p.live.used]
  unfold Runtime.Format.report expected unconsumed
  rw [p.count,←p.inputs,←p.outputs]

end Vive.C.Service.Body.Scheduling.Messages
