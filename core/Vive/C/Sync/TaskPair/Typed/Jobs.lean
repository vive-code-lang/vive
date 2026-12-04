-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Join
import Vive.C.Sync.TaskPair.Typed.Progress

/-! At the join the scheduler contains two successful task-attempt returns. The primary supplies a tagged Request containing the argument, and the sibling supplies a tagged configured word. Both tags select the failure arm on zero input and the finished arm otherwise. The actual result is in slot two of each returned child frame. -/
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

def primary (n : UInt64) := Value.record [.word (if zero n then 1 else 0),.record [.word n]]
def sibling (c : Config) (n : UInt64) := Value.record [.word (if zero n then 1 else 0),.word (if zero n then c.error else c.success)]

theorem primary_eq (x : Sample z) : (env x).value (leftTag z) = some (primary x.arg) := by
  have cls : zero x.arg = z := x.eq
  unfold primary
  rw [cls]
  cases z
  · rfl
  · rw [show x.arg = 0 from of_decide_eq_true cls]; rfl

theorem sibling_eq (x : Sample z) : (env x).value (rightTag c z) = some (sibling c x.arg) := by
  unfold sibling
  rw [show zero x.arg = z from x.eq]
  cases z <;> rfl

def Completed (t : Segments.Thread) (val : Value) :=
  ∃ slots bs, t = .returned (.returned true slots) noGrants bs ∧ slots[2]? = some (some val)

private theorem staged {frame : Frame} (slot : frame[2]? = some term_)
    (ready : (Segments.Head.returned (p := p) true frame).at (env x) task)
    (eq : (env x).value term_ = some val) : Completed task val := by
  obtain ⟨bs,rfl⟩ := ready
  exact ⟨_,bs,rfl,by simp [Library.Adapter.Env.slots,slot,eq]⟩

theorem Arrived.jobs (arrived : Arrived t last) (live : Source.On t x.runtime actors) :
    Completed actors.left (primary x.arg) ∧ Completed actors.right (sibling c x.arg) := by
  obtain ⟨l,r⟩ := arrived.ended (x := x) live
  exact ⟨staged last.first_ l (primary_eq x),staged last.second r (sibling_eq x)⟩

theorem Gate.results (gate : Gate pl lib e x cfg banks w h pre admit a v k)
    (run : x.runtime.policy.admitParallel && admit tick a) (enough_ : Enough (begin_ z pl.fork) clk i) :
    ∃ n tries t b v' k', During pl lib e x cfg banks w h admit (pre ++ tick :: span clk i n) a b v' k' t (reactions z tries) ∧
      Completed b.left (primary x.arg) ∧ Completed b.right (sibling c x.arg) := by
  obtain ⟨len,tries,u,tour,end_⟩ := pl.runs enough_
  obtain ⟨b,v',k',parked⟩ := gate.participates run tour
  exact ⟨len,tries,u,b,v',k',parked,end_.jobs (x := x) parked.2.2.2.2.1⟩

end Vive.C.Sync.TaskPair.Typed
