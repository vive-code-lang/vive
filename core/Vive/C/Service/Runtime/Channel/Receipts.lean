-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Channel.History

/-!
# Receipt sequences reconstructed from the interleaving

As the monitor commits, the send journal appends successful inputs
in order. Its consumed prefix is the sequence of successful receive
results, including calls that omitted the optional output pointer.
-/
namespace Vive.C.Service.Runtime

namespace Channel
open Mutex (Event Trace History)

def prefix_ (q : Queue) := q.journal.sent.take q.received

def wrote (e : Event) := match e.call.method,e.answer with
  | .send,.ok (.returned (some true) _) => some e.call.input.args.word
  | _,_ => none

def took (e : Event) := match e.call.method,e.answer with
  | .recv,.ok (.returned (some true) f) => some f.local_.last
  | _,_ => none

def Added (before after : Queue) (e : Event) :=
  after.journal.sent = before.journal.sent ++ (wrote e).toList ∧
    prefix_ after = prefix_ before ++ (took e).toList

private theorem take {q : Queue} (valid : q.Valid) (full : q.full) :
    q.journal.sent.take ((q.received+1)%2^64) = prefix_ q ++ [q.pending] := by
  rw [Nat.mod_eq_of_lt valid.fits,←valid.size full,List.take_length,←valid.held full]
  exact (List.take_append_drop _ _).symm

variable (cert : Certificate files true)
include cert

theorem added {e : Event} (ok : e.valid files true .channel) (valid : Queue.Valid (e.before .channel)) :
    Added (e.before .channel) (e.after .channel) e := by
  obtain ⟨who,run⟩ := e.rule cert ok
  let f := e.call.input
  change f.queue.Valid at valid
  change Added f.queue _ _
  cases res : e.answer with
  | error => simp [Added,wrote,took,res,Event.after,Event.before,Mutex.read,f]
  | ok out =>
    cases out with
    | waiting => simp [Added,wrote,took,res,Event.after,Event.before,Mutex.read,f]
    | returned b z =>
      rw [res] at run
      simp only [Event.after,res,Mutex.read]
      rcases who with op | op | op <;> rw [op] at run
      · rcases sent run with ⟨rfl,same⟩ | ⟨_,rfl,_,_,wrote_,eq⟩
        · simp [Added,same,wrote,took,op,res,f]
        · have event := Journal.appended wrote_
          simp [Added,wrote,took,op,res,eq,event,prefix_,f,List.take_append_of_le_length valid.used]
      · rcases received run with ⟨rfl,same⟩ | ⟨rfl,full,eq,_,last,_⟩
        · simp [Added,same,wrote,took,op,res,f]
        · have val := take valid full
          simpa [Added,wrote,took,op,res,eq,prefix_,last,f] using val
      · change close f = _ at run
        cases run
        cases sending : f.args.tx <;> simp [Added,wrote,took,op,Frame.wake,prefix_,sending]

theorem appended (h : History files true .channel s es t) (valid : Queue.Valid s) :
    t.journal.sent = s.journal.sent ++ es.filterMap wrote ∧
      prefix_ t = prefix_ s ++ es.filterMap took := by
  induction h with
  | nil => simp
  | @cons e s es t ok eq _ ih =>
    rw [←eq] at valid ⊢
    obtain ⟨a,b⟩ := added cert ok valid
    obtain ⟨c,d⟩ := ih (preserve cert _ ok valid)
    rw [c,d,a,b]
    cases x : wrote e <;> cases y : took e <;> simp [x,y,List.append_assoc]

theorem receipts (tr : Trace files true .channel lanes (.vacant (Queue.mk tx rx false 0 {} 0)) es t) :
    t.snapshot.journal.sent = es.filterMap wrote ∧ prefix_ t.snapshot = es.filterMap took :=
  appended cert (tr.serial trivial).1 (Queue.initially tx rx)

end Channel

end Vive.C.Service.Runtime
