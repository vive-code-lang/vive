-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Packet
import Vive.C.Sync.Lock.Typed.Local
import Vive.C.Sync.Runtime.Effects

/-! Post a typed packet through the actual synchronization provider. The binding retains the physical request, allowed handle, exact reply and raw events in the updated host. A sequence also tracks the reference memory changes at allocation and retirement. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}

abbrev Services := Runtime.Choices
abbrev Host := Runtime.State
abbrev Table := Shared.Heap Value

def Packet.given (r : Packet UInt64) (e : Services) (h : Host) :=
  e r.op.symbol (r.slots false) h

def Packet.call (r : Packet UInt64) (e : Services) (h : Host) := r.request (r.given e h)

def Issued (_lib : Installed text) (e : Services) (h : Host) (message : Packet UInt64) (k : Host) :=
  let q := message.call e h
  ∃ (out : Shared.Outcome Value) (valid : Shared.Live out.heap),
    Shared.Ready h.heap q ∧ Shared.run text h.heap q = some out ∧ out.reply = message.answer ∧ k = h.update q out valid

variable {h k : Host} {m : Packet UInt64}

theorem issued (lib : Installed text) (ready : Shared.Ready h.heap (m.call e h))
    (ok : Shared.run text h.heap (m.call e h) = some ⟨table_,m.answer,events⟩) :
    ∃ k, Issued lib e h m k ∧ k.heap = table_ := by
  have live := (lib.shared.step h.valid ready ok).live h.valid
  exact ⟨_,⟨_,live,ready,ok,rfl,rfl⟩,rfl⟩

theorem Issued.answers (sent : Issued lib e h m k) (mem : Memory) :
    Segments.Responds (driver lib e) m.op.symbol mem h k (m.slots false) m.ok (m.slots true) := by
  obtain ⟨out,valid,ready,ran,reply,rfl⟩ := sent
  intro d target
  unfold driver; rw [target]
  dsimp only
  rw [Runtime.shared_eq,m.decode]
  change Runtime.shared lib.shared h (m.call e h) mem = _
  unfold Runtime.shared
  rw [dif_pos ready]
  rw [lib.shared.run] at ran
  split
  · rename_i impossible; cases ran.symm.trans impossible
  · rename_i t found
    cases ran.symm.trans found
    rw [reply]
    exact congrArg (fun v => Except.ok (v,h.update (m.call e h) out valid)) m.result

theorem Issued.provides {q : Packet Term} (one : Issued lib e h (q.map x.eval) k) :
    q.question.replied (env x) (driver lib e) h k := by
  have sent := one.answers x.mem
  rw [Packet.op_map,Packet.ok_map,←Packet.mapped,←Packet.mapped] at sent
  exact sent

structure State where
  mem : Memory
  host : Host

def Serves (lib : Installed text) (e : Services) (policy : Core.RunPolicy) (s : State) (event : Message UInt64) (t : State) :=
  match event with
  | .local_ a => a.permitted policy s.mem ∧ t = {s with mem := a.after_ policy s.mem}
  | .raw q => t.mem = s.mem ∧ Issued lib e s.host q t.host

inductive Stream (lib : Installed text) (e : Services) (policy : Core.RunPolicy) : State → List (Message UInt64) → State → Prop
  | nil : Stream lib e policy a [] a
  | cons (event : Serves lib e policy a op mid) (tail : Stream lib e policy mid ops last) :
      Stream lib e policy a (op::ops) last

theorem Stream.append (a : Stream lib e policy first xs mid) (b : Stream lib e policy mid ys last) :
    Stream lib e policy first (xs++ys) last := by
  induction a with
  | nil => exact b
  | cons one _ ih => exact .cons one (ih b)

theorem Stream.words (s : Stream lib e policy first xs last) : last.host.words = first.host.words := by
  induction s with
  | nil => rfl
  | @cons a op mid _ _ one _ ih =>
    rw [ih]
    cases op
    · rw [one.2]
    · obtain ⟨_,_,_,_,_,eq⟩ := one.2
      rw [eq]; rfl

end Vive.C.Sync.Lock.Typed
