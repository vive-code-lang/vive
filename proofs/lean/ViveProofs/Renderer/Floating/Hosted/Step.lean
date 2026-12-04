-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Pair

/-!
# Paired transitions for a mixed graph with ambient effects

At an ordinary block or ordinary call the C step agrees with the
canonical reference and leaves the provider state intact. At a
terminal call the entered numeric handler supplies the same reply
and state transition on both sides. The typed stack invariant and
the instruction-cost inequality are restored at each successor.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference Machine
open Native.FloatingC.Hosted (Image)
open Native.FloatingC.Group (Member Bridge)
open Native.FloatingC.Flow (Point)
open Vive.C.Scalar (Store)
open Vive.C.Floating.Hosted (pending)
open Arithmetic.Floating (Prediction)
open Group (Situated)

variable {p : Checked} {u : Vive.C.TranslationUnit} {img : Image p name sym u}
variable {f : Member p u} {b : Bridge p u} {pc : Nat} {s : Slots} {store : Store}

abbrev Compatible (img : Image p name sym u) (platform : Vive.C.Floating.Platform) :=
  Group.Compatible img platform Prediction.reference

private theorem plain (step : Group.Motion img policy Prediction.reference mem cost frame_ stack dst) :
    ∃ src, advance p policy frame_ stack mem = .ok src ∧ Related img mem cost src dst := by
  cases step with
  | done ret here =>
    refine ⟨_,?_,.done ret here⟩
    simp [Machine.advance,ret,pure,Except.pure]
  | more move here spent => exact ⟨_,move.canonical (fun _ _ h => h),.more here spent⟩

private theorem paired (step : Group.Motion img policy Prediction.reference mem cost frame_ stack
      (Group.next u platform (Group.state f pc store parents)))
    (local_ : pending u.definitions (Group.state f pc store parents) = none) :
    Agreement img policy platform host frame_ stack mem cost (Group.state f pc store parents) start := by
  obtain ⟨_,src,match_⟩ := plain step
  have target {next stop} : Target u platform host (Group.state f pc store parents) start next stop ↔
      next = Group.next u platform (Group.state f pc store parents) ∧ stop = start := by
    simp only [Target,Vive.C.Floating.Hosted.Step,local_]
  constructor
  · intro next stop h
    cases h with
    | ordinary ran =>
      cases Except.ok.inj (src.symm.trans ran)
      exact ⟨_,target.mpr ⟨rfl,rfl⟩,match_⟩
    | foreign call => exact (call.no_ordinary policy _ src).elim
  · intro next stop h
    obtain ⟨rfl,rfl⟩ := target.mp h
    exact ⟨_,.ordinary src,match_⟩

private theorem local_pending (point : Point f.proc f.worker f.pcs pc) :
    pending u.definitions (Group.state f pc store parents) = none := by
  rcases point with ⟨_,_,_,block,rule,_⟩ | ⟨plan,at_⟩
  · cases rule <;> simp [Group.state,pending,block,Native.FloatingC.Flow.assignment,Native.FloatingC.Flow.branch]
  obtain ⟨_,_,_,block,rule,_⟩ := plan.points _ at_
  cases rule <;> simp [Group.state,pending,block,Native.FloatingC.Flow.assignment,Native.FloatingC.Flow.branch]

private theorem worker_pending (fetch : b.Source) (valid : b.Valid claims) :
    pending u.definitions (Group.state b.caller b.pc store parents) = none := by
  simp [Group.state,pending,Group.target fetch,valid.resolved,guard]

theorem match_step (here : Situated img cost frame_ stack state_) (model : Compatible img platform) :
    Agreement img policy platform host frame_ stack mem cost state_ start := by
  cases here with
  | @live _ _ _ f pc store _ n active held =>
    rcases f.view.body.sites _ active.here.listed with point | open_
    · exact paired (Group.local_move active held point model) (local_pending point)
    obtain ⟨r,fetch⟩ := Option.isSome_iff_exists.mp open_.2
    rcases img.calls f active.member _ active.here.listed _ fetch with ⟨g,mem_,valid⟩ | ⟨service,valid⟩
    · let b : Bridge p u := ⟨f,pc,r,g⟩
      refine paired ?_ (worker_pending (b := b) fetch valid)
      rw [Group.call_step (b := b) fetch]
      exact Group.push (b := b) active held fetch valid mem_
    · exact handler valid fetch active held

end ViveProofs.Renderer.Floating.Hosted
