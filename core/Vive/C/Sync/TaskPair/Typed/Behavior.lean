-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Outcome
import Vive.C.Sync.TaskPair.Observation
import Vive.C.Sync.Scheduled.Unique

/-! An observable source run ranges over the actual admission, policy and finite priorities with a fixed host and allocation choice. Its status and result slot determine the word. The journal projects the raw physical effects from the host. The exact set of observations consists of the feasible launch outcomes and any finite number of initial clear polls. -/
namespace Vive.C.Sync.TaskPair.Typed

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Core.Reference Interleaving
open Core.Reference.Library.Adapter (Payload Symbol Number)
open Source (Input Obj Field Frame Demand Head Cursor field demand demands Ref Actors)
open Runtime (State Installed driver)
open Segments (Clock span)
variable {p : Core.Checked} {c : Config} {z : Bool} {x : Sample z} {r : Ref p}
open Source (Move Play priority index)
variable {tm t : Timer p} {nodes : List (Node (Head p))} {last : Last c z}
open Source (Permit Events)
open Scheduler (World Activation)
variable {lib : Installed text} {e : Runtime.Choices} {h k : State} {w : World} {cfg : Segments.Options} {admit : Permit}
variable {pl : PlanAt r c z}
open Segments (middle)
variable {pick : Option UInt64} {arg : UInt64} {clk : Clock} {pol : Core.RunPolicy}
open Scheduled (Note recorded)

def Behavior (lib : Installed text) (e : Runtime.Choices) (p : Core.Checked) (r : Core.CheckedProc) (cfg : Segments.Options)
    (banks : Array System.Row) (w : World) (h : State) (arg : UInt64) (v : Option UInt64) (xs : List Note) (table : Atomic.Heap) :=
  ∃ pol ticks admit slots grants bs final_ k,
    Hosted.run (driver lib e) p cfg pol (entry r arg banks) (w,h) ticks admit = .ok (.returned (.returned v.isSome slots) grants bs,final_,k) ∧
    slots[1]? = some (v.map Value.word) ∧ recorded h k = xs ∧ k.words = table

private theorem same {v w : Option UInt64} (eq : some (v.map Value.word) = some (w.map Value.word)) : v = w := by
  cases v <;> cases w <;> simp_all

theorem Plan.observations (plan : Plan r c) (choose : Source.choice e h 0 = pick) (free : Fresh h.words pick) :
    Behavior lib e p r.body cfg banks w h arg val xs t' ↔ Observed c arg pick h.words val xs t' := by
  constructor
  · rintro ⟨_,_,_,slots,_,_,_,k,ran,output,rfl,rfl⟩
    obtain ⟨go,i,_,eq,_,slots_,_,log,ret⟩ := plan.all lib choose free ran
    obtain ⟨_,rfl⟩ := Machine.Stop.returned.inj eq
    exact ⟨⟨go,same (output.symm.trans slots_.2),i,log.served.2.log⟩,ret⟩
  · rintro ⟨⟨go,rfl,i,rfl⟩,rfl⟩
    obtain ⟨ticks,slots,bs,end_,k,ran,_,staged,log,table⟩ := plan.realizes (cfg := cfg) (banks := banks) (w := w) lib choose free arg go i
    exact ⟨_,ticks,_,slots,_,bs,end_,k,ran,staged.2,log.served.2.log,table⟩

end Vive.C.Sync.TaskPair.Typed
