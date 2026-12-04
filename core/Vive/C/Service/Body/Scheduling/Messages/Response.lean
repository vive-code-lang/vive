-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Messages.Calls

/-!
# Matching FIFO outcomes to their C continuations

A return selects its parsed successor, updates the thread-local
observations and writes the received word when given a destination.
A wait parks the original request with its arguments intact.
-/
namespace Vive.C.Service.Body.Scheduling.Messages

open Vive.Runtime.Service (RunOptions)

open Runtime (Queue)
open Runtime.Mutex (Event)

def labelOK (c : Call) (b : Option Bool) (label : String) : Bool :=
  match c.labels,b with
  | none,none => true
  | some (y,n),some ok => label == if ok then y else n
  | _,_ => false

def outputOK (c : Call) (v : Option UInt64) (w : World) (t : Thread) :=
  v.all fun value => decide (c.dst.bind (get w t.frame) = some (.word value))

def parked : Option Task → Bool
  | some (.blocked ..) => true
  | _ => false

def reply (mode io : Bool) (op : Call) (e : Event) (path : Path) (z : State) : Bool :=
  let leaf := z.1.locate path
  (current leaf).any fun t =>
    match e.answer with
    | .error _ => false
    | .ok .waiting =>
      parked leaf && decide (local_ t.seen = e.call.input.local_) &&
        decide ((issue mode z path io).map Prod.fst = some op)
    | .ok (.returned b f) =>
      !parked leaf && labelOK op b t.frame.next && decide (local_ t.seen = f.local_) && outputOK op f.output z.2 t

def responds (mode : Bool) (s : State) (path : Path) (io : Bool) (z : State) :=
  match issue mode s path io with
  | none => ((statement (s.1.locate path)).bind atSite).isNone
  | some (call,e) => reply mode io call e path z

def target (old : Queue) : Option Event → Queue
  | none => old
  | some e => e.after .channel

def Entry (mode : Bool) (s : State) (path : Path) (io : Bool) (z : State) :=
  responds mode s path io z ∧
    project mode (view z.2) = target (project mode (view s.2)) (markAt mode s path io)
instance : Decidable (Entry m s p io z) := by unfold Entry; infer_instance

variable {s z : State} {p : Path} {mode io : Bool}

theorem Entry.reply (ok : Entry mode s p io z)
    (called : ((statement (s.1.locate p)).bind atSite).isSome) :
    ∃ op e, issue mode s p io = some (op,e) ∧ Messages.reply mode io op e p z := by
  have resp := ok.1
  cases h : issue mode s p io with
  | none =>
    simp only [responds,h] at resp
    cases e : (statement (s.1.locate p)).bind atSite <;> rw [e] at resp called <;> contradiction
  | some pair =>
    rcases pair with ⟨op,e⟩
    exact ⟨_,_,rfl,by simpa only [responds,h] using resp⟩

theorem Entry.normal (ok : Entry mode s p io z) (called : markAt mode s p io = some e) : e.answer.isOk := by
  have resp := ok.1
  unfold markAt at called
  cases h : issue mode s p io with
  | none => simp [h] at called
  | some pair =>
    rcases pair with ⟨op,ev⟩
    simp only [responds,h] at resp
    by_cases lock : locked ev
    · simp [h,lock,Option.filter] at called
      cases called
      cases out : e.answer
      · unfold Messages.reply at resp
        cases found : current (z.1.locate p) <;> simp [out,found] at resp
      · rfl
    · simp [h,lock,Option.filter] at called

end Vive.C.Service.Body.Scheduling.Messages
