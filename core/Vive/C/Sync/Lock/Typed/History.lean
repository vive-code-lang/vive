-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Host

/-! Read raw shared-cell packets from the synchronization provider’s actual history, retaining the singleton word carried into creation, across each unlock and out of the root. The recorded packet stream of a completed trace is exactly its provider subsequence. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}

private def payload : Value → Option UInt64
  | .buffer _ xs => match (xs[0]? : Option Value) with | some (.word v) => some v | _ => none
  | _ => none

def packet : Shared.Request Value → Shared.Reply Value → Option (Packet UInt64)
  | .create b ..,.id k => do return .create (←payload b) (some k)
  | .create b ..,.refused => do return .create (←payload b) none
  | .release k,.ack => some (.release k)
  | .lock k _ w _,.refused => some (.lock k w none)
  | .lock k _ w _,.value b => do return .lock k w (some (←payload b))
  | .unlock k _ b,.ack => do return .unlock k (←payload b)
  | .close k _,.refused => some (.close k none)
  | .close k _,.value b => do return .close k (some (←payload b))
  | _,_ => none

theorem projected (q : Packet UInt64) : packet (q.request opt) q.answer = some q := by
  cases q <;> first | rfl | (rename_i v; cases v <;> rfl)

def observed : Runtime.Event → Option (Packet UInt64)
  | .shared op ans _ => packet op ans
  | _ => none

def offsite : Message W → Option (Packet W)
  | .raw pkt => some pkt
  | _ => none

def packets (xs : List (Message W)) := xs.filterMap offsite

def history (h : Host) := h.past.reverse.filterMap observed

theorem Issued.log (one : Issued lib e h q k) : history k = history h ++ [q] := by
  obtain ⟨a,_,_,_,out,rfl⟩ := one
  simp [history,Runtime.State.update,observed,out,Packet.call,projected]

theorem Stream.log (s : Stream lib e pol a xs z) : history z.host = history a.host ++ packets xs := by
  induction s with
  | nil => simp [packets]
  | @cons a op mid xs last one _ ih =>
    rw [ih]
    cases op
    · rw [one.2]; rfl
    · rw [one.2.log]; simp [packets,offsite,List.append_assoc]

end Vive.C.Sync.Lock.Typed
