-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.State
import Vive.C.Service.Frame

/-!
# Reading a printed FIFO span from the observed queue

The native reporter iterates a half-open interval. Its end
can depend on whether the receiver has closed. A range fits
when its upper bound lies inside the initialized prefix.
-/
namespace Vive.C.Service.Runtime.Format

inductive Bound where
  | zero
  | count
  | received
  deriving DecidableEq, Repr

def Bound.index (q : Queue) : Bound → Nat
  | .zero => 0
  | .count => q.journal.sent.length
  | .received => q.received

structure Range where
  start : Bound
  live : Bound
  closed : Bound
  deriving DecidableEq, Repr

def Range.read (r : Range) (q : Queue) : Option (List UInt64) :=
  let stop := (if q.rx then r.live else r.closed).index q
  if stop ≤ q.journal.sent.length then some ((q.journal.sent.take stop).drop (r.start.index q)) else none

structure Spans where
  sent : Range
  received : Range
  discarded : Range
  deriving DecidableEq, Repr

def Spans.standard : Spans := ⟨⟨.zero,.count,.count⟩,⟨.zero,.received,.received⟩,⟨.received,.received,.count⟩⟩

def Spans.read (s : Spans) (q : Queue) : Option ChannelReport := do
  return ⟨← s.sent.read q,← s.received.read q,← s.discarded.read q⟩

def report (q : Queue) : ChannelReport :=
  let sent := q.journal.sent
  ⟨sent,sent.take q.received,if q.rx then [] else sent.drop q.received⟩

theorem Spans.correct (room : q.received ≤ q.journal.sent.length) :
    Spans.standard.read q = some (report q) := by
  have end_ : ((q.journal.sent.take q.received).drop q.received) = [] := by
    apply List.drop_eq_nil_of_le
    simp only [List.length_take,Nat.min_eq_left room,Nat.le_refl]
  cases state : q.rx <;> simp [standard,read,report,Range.read,Bound.index,state,room,end_]

inductive Payload where
  | first
  | observed
  deriving DecidableEq, Repr

def Payload.load (p : Publication) : Payload → Option Nat
  | .first => p.first
  | .observed => p.observed

structure Display where
  guard_ : Payload
  content : Payload
  deriving DecidableEq, Repr

def Display.read (d : Display) (p : Publication) : Option (Option Nat) :=
  if (d.guard_.load p).isSome then (d.content.load p).map some else some none

def Display.standard : Display := ⟨.observed,.observed⟩

theorem Display.correct : Display.standard.read p = some p.observed := by
  cases obs : p.observed <;> simp [read,standard,Payload.load,obs]

end Vive.C.Service.Runtime.Format
