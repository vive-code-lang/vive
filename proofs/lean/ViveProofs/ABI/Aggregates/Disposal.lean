-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Disposal
import Vive.Core.Reference.InstructionStep

namespace ViveProofs.ABI.Aggregates.Disposal
open Vive Vive.Core Reference Reference.Machine
open Native.MappedC.Bodies (Disposal)
open Vive.C.Mapped

private theorem words (xs : List UInt64) : release (.record (xs.map Value.word)) m = m := by
  rw [release]
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [release] using ih

def input (xs : List UInt64) : Slots := #[some (.record (xs.map Value.word))]

variable (c : Disposal src name sym u) (xs : List UInt64)

private theorem inlet : liveAt (entrySlots c.proc (input xs)) 0 = .ok (.record (xs.map Value.word)) := by
  simp [liveAt,entrySlots,input,Array.getElem?_append_left]

theorem source (fuel : Nat) :
    exec src policy (fuel+2) (frame c.proc (input xs)) [] m =
      .ok (.returned c.ok ((entrySlots c.proc (input xs)).set! 0 none),m) := by
  simp [exec,advance,frame,c.drop,c.exit,runOp,inlet,words,bind,Except.bind,pure,Except.pure]

open Body.Providers
open Vive.C.Scalar.Foreign (drive BlockEffect Service)
variable {cells : Body.Cells} (typed : cells 0 = some (.product (xs.map Body.Datum.word))) (width : xs.length = c.width)

private theorem fields (ys : List UInt64) : (ys.map Body.Datum.word).mapM wordMember = some ys := by
  induction ys <;> simp [List.mapM_cons,wordMember, *]

include typed width

theorem request :
    effect (program u) space c.worker ⟨c.worker.entry,cells⟩ [] = .query
      ⟨c.hook,(xs.map some).toArray,fun _ => .running c.worker ⟨c.call.yes,cells⟩ []⟩ := by
  have ds : (program u).declarations = u.declarations := rfl
  simp [effect,Body.step,c.entry,Body.enter,Option.isNone_iff_eq_none.mp c.foreign,offer,
    Option.isNone_iff_eq_none.mp c.void,disposal,ds,c.bound,typed,width,fields,guard]

theorem worker (service : Service σ) (st : σ) (fuel : Nat) :
    Body.Providers.invoke u space service sym cells st (fuel+2) =
      (.returned c.ok cells,(service c.hook (xs.map some).toArray st).2) := by
  have done : effect (program u) space c.worker ⟨c.call.yes,cells⟩ [] = .pure (.returned c.ok cells) := by
    simp [effect,Body.step,c.returned,Body.finish]
  unfold Body.Providers.invoke Program.run
  simp only [Body.start,c.called,drive,dispatch,request c xs typed width,BlockEffect.run,done]
  cases fuel <;> rfl

theorem running (service : Service σ) (st : σ) (small : fuel < 2) :
    exec src policy fuel (frame c.proc (input xs)) [] m = .error "value execution exhausted its instruction fuel" ∧
    ∃ pc, (Body.Providers.invoke u space service sym cells st fuel).1 = .running c.worker ⟨pc,cells⟩ [] := by
  rcases (show fuel = 0 ∨ fuel = 1 by omega) with rfl | rfl
  · exact ⟨rfl,c.worker.entry,by simp [Body.Providers.invoke,Program.run,Body.start,c.called,drive]⟩
  refine ⟨?_,c.call.yes,?_⟩
  · simp [exec,advance,frame,c.drop,runOp,inlet,bind,Except.bind,pure,Except.pure]; rfl
  · simp [Body.Providers.invoke,Program.run,Body.start,c.called,drive,dispatch,request c xs typed width,BlockEffect.run]

end ViveProofs.ABI.Aggregates.Disposal
