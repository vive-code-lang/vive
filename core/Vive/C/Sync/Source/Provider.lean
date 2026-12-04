-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Demand
import Vive.C.Sync.Native.Batches
import Vive.C.Sync.Scheduled.Ledger

/-! Reify a legal physical atomic request as one actual driver reply. Its post-state records the low-level effects in execution order. Joining consecutive replies gives both the scheduled raw ledger and the typed supplies needed to follow a validated source path. -/
namespace Vive.C.Sync.Source

open Core.Reference.Interleaving
open Runtime (State Choices Installed driver)
open Scheduled (Note Records)
open Atomic (Heap)
open Native (Recipe Keys notes)
open Joined (Sends)
variable {lib : Installed text} {e : Choices} {x : Input} {r : Recipe} {n : Note}

def Assigned (e : Choices) (h : State) (q : Atomic.Request) := q.allocation (e q.op.symbol q.args h).key

def Received (_lib : Installed text) (e : Choices) (h : State) (n : Note) (k : State) :=
  ∃ (out : Atomic.Outcome) (valid : Atomic.Live out.heap), Assigned e h n.call ∧ Atomic.Ready h.words n.call ∧
    Atomic.run text h.words n.call = some out ∧ out.reply = n.reply ∧ k = h.post n.call out valid

theorem receive {h : State} {tail : Heap} (lib : Installed text) (allowed : Assigned e h n.call)
    (ready : Atomic.Ready h.words n.call) (sent : Sends h.words n tail) :
    ∃ k, Received lib e h n k ∧ k.words = tail := by
  unfold Sends Joined.query at sent
  obtain ⟨out,ok,fields_⟩ := Option.map_eq_some'.mp sent
  have run := (lib.atom.run _ _).trans ok
  have live := lib.atom.live h.live ready run
  exact ⟨_,⟨out,live,allowed,ready,run,congrArg Prod.fst fields_,rfl⟩,congrArg Prod.snd fields_⟩

theorem Received.answers (one : Received lib e h n k) (m : Core.Reference.Memory) :
    Segments.Responds (driver lib e) n.call.op.symbol m h k n.call.args n.reply.ok (n.call.raw n.reply.output) := by
  obtain ⟨out,live,allowed,ready,ran,reply,rfl⟩ := one
  intro d symbol
  unfold driver; rw [symbol]
  dsimp only
  rw [Runtime.atomic_eq,n.call.operands allowed]
  rw [lib.atom.run] at ran
  dsimp only
  unfold Runtime.atomic
  rw [dif_pos ready]
  split
  · rename_i bad; cases ran.symm.trans bad
  · rename_i q eq
    cases ran.symm.trans eq
    rw [←reply]; rfl

theorem Received.provides (one : Received lib e h (r.note x.keys) k) :
    (demand r).replied (env x) (driver lib e) h k := by
  unfold Segments.Request.replied
  rw [symbol (x := x.keys),args,offered]
  exact one.answers _

inductive Events (lib : Installed text) (e : Choices) : State → List Note → State → Prop where
  | nil : Events lib e h [] h
  | next (one : Received lib e h action j) (tail : Events lib e j xs k) : Events lib e h (action::xs) k

theorem Events.append (first_ : Events lib e h xs k) (second_ : Events lib e k ys j) : Events lib e h (xs++ys) j := by
  induction first_ with
  | nil => exact second_
  | next one _ ih => exact .next one (ih second_)

theorem Events.served (chain : Events lib e h xs k) : k.heap = h.heap ∧ Records text h xs k := by
  induction chain with
  | nil => exact ⟨rfl,[],rfl,.empty⟩
  | @next h n _ _ k one _ ih =>
    rcases n with ⟨q,reply⟩
    obtain ⟨out,live,_,ready,ran,eq,rfl⟩ := one
    obtain ⟨cells,raw,record,ledger⟩ := ih
    change out.reply = reply at eq
    subst reply
    refine ⟨cells,_,?_,.post ready ran ledger⟩
    simpa [State.post,List.append_assoc] using record

theorem Events.supplies (chain : Events lib e h (notes x.keys rs) k) :
    Segments.Supplies (driver lib e) (env x) (demands rs) h k := by
  induction rs generalizing h with
  | nil => cases chain; exact .nil
  | cons r rs ih => cases chain with | next sent tail => exact .cons sent.provides (ih tail)

end Vive.C.Sync.Source
