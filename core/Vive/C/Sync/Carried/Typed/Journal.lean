-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Step

/-! The observed raw journal records each actual provider operation, its input slots and its staged reply. Local buffer actions leave the host untouched. Projecting the stored events of a completed source method yields exactly the remote part of its common transfer script. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells atom share held key)
open Scheduler (World Activation)
open Segments (Clock span)
open Runtime (Installed driver)
open Adapter (Env Payload Fields)
variable {p : Core.Checked} {x : Sample} {r : Role} {d : Decision}

variable {lib : Installed text} {e : Runtime.Choices} {h k : Host}
variable {f : Ref p}

structure Record where
  symbol : String
  input : Slots
  success : Bool
  output : Slots

def observed : Runtime.Event → Option Record
  | .shared q rsp _ => rsp.ok.map (fun ok => ⟨q.op.symbol,q.args,ok,q.slot rsp⟩)
  | _ => none

def note (x : Sample) : Call → Option Record
  | .raw r ok => some ⟨r.symbol,raw x r false,ok,raw x r ok⟩
  | _ => none

def journal (h : Host) := h.past.reverse.filterMap observed

theorem projected (x : Sample) (r : Role) (ok : Bool) :
    observed (.shared (request_ x r pick_) (answer_ x r ok) es) = note x (.raw r ok) := by
  cases ok <;> cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

theorem Received.journal (receipt : Received x r ok lib e h k) :
    journal k = journal h ++ (note x (.raw r ok)).toList := by
  obtain ⟨out,_,_,eq,rfl⟩ := receipt
  simp [Typed.journal,Runtime.State.update,eq,call,projected,note]

theorem Received.length (receipt : Received x r ok lib e h k) : k.past.length = h.past.length+1 := by
  obtain ⟨out,_,_,_,rfl⟩ := receipt
  rfl

theorem Stream.recorded {a b : State} (flow : Stream lib e x a xs b) :
    journal b.host = journal a.host ++ xs.filterMap (note x) ∧ b.host.words = a.host.words := by
  induction flow with
  | nil => simp
  | @cons a msg mid xs last one _ ih =>
    rw [ih.1,ih.2]
    cases msg
    · rw [one.2]; exact ⟨rfl,rfl⟩
    · rw [one.2.journal]
      refine ⟨by simp [note,List.append_assoc],?_⟩
      obtain ⟨out,_,_,_,eq⟩ := one.2
      rw [eq]; rfl

end Vive.C.Sync.Carried.Typed
