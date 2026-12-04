-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Alignment

/-! Construct a source provider and reservation policy from the decisions of a physical execution. The index counts completed provider calls in the actual host journal. The ordinary environment instead uses the same allocation, mutex and try-lock hooks directly. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}


variable {v : Values UInt64} {service : Service}

def intentions (v : Values UInt64) (service : Service) (i : Nat) : List (Message UInt64) → List Shared.External
  | [] => []
  | .local_ _ :: xs => intentions v service (i+1) xs
  | .raw q :: xs => desired v service i q :: intentions v service (i+1) xs

def sourcePolicy (service : Service) (m : Memory) := Core.Native.ObjectC.Buffers.observed (service 0 .init).alloc m 1 8

def supply (start : Host) (choices : List Shared.External) : Services :=
  fun _ _ h => (choices[h.past.length-start.past.length]?).getD ⟨none,false,0,false,none⟩

private def Follows (e : Services) (offset : Nat) (xs : List Shared.External) :=
  ∀ (j : Nat) m, xs[j]? = some m → ∀ sym args (h : Host), h.past.length = offset + j → e sym args h = m

private theorem Issued.length {a k : Host} (step : Issued lib e a q k) : k.past.length = a.past.length + 1 := by
  obtain ⟨_,_,_,_,_,rfl⟩ := step
  rfl

private theorem follows {h : Host} (from_ : Follows e h.past.length (intentions v service i msgs)) :
    Reads lib v service e h i msgs := by
  induction msgs generalizing i h with
  | nil => trivial
  | cons msg rest ih =>
    cases msg
    · exact ih from_
    · rename_i pkt
      refine ⟨from_ 0 _ rfl _ _ h rfl,fun k one => ih ?_⟩
      intro j pick there sym args host len
      exact from_ (j+1) pick there sym args host (by have := one.length; omega)

def decisions (v : Values UInt64) (service : Service) (k : PathKind) (h : Host) :=
  supply h (intentions v service 0 (messages v k))

theorem reads : Reads lib v service (decisions v service k h) h 0 (messages v k) := by
  apply follows
  intro j m pick sym args s len
  unfold decisions supply
  rw [show s.past.length - h.past.length = j by omega,pick]; rfl

def usual (o : Choices) : Services := fun name args _ =>
  let busy := if name == Shared.Op.lock.symbol then (match (args[1]? : Option (Option Value)) with | some (some (.word w)) => w == 0 && o.source.denied | _ => false) else false
  {o.source with denied := busy, observed := none}

theorem reads_usual (o : Choices) : Reads lib v o.usual (usual o) h i msgs := by
  induction msgs generalizing i h with
  | nil => trivial
  | cons msg _ ih =>
    cases msg
    · exact ih
    · rename_i pkt
      refine ⟨?_,fun _ _ => ih⟩
      cases pkt <;> rfl

end Vive.C.Sync.Lock.Typed
