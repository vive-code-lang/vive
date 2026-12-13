-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Frames
import ViveProofs.Renderer.Floating.Group.Platform

/-!
# One mixed C step and its corresponding Core step

The group certificate selects a local operation or an ordinary
call at the current label. A local execution extends to the actual
stack of suspended callers. Return blocks either restore the caller
or publish the root's terminal state. At each step the resulting
IEEE payload is the one selected on the C side.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Store)
open Native.FloatingC.Group (Member Bridge Image)
open Vive.C.Floating (Worker)
open Vive.C.Floating.Program (Saved resolve)

variable {p : Checked} {u : Vive.C.TranslationUnit} {links : Native.FloatingC.Group.Links p u} {f : Member p u} {b : Bridge p u}
variable {pc : Nat} {s : Slots} {store : Store}
variable {img : Image p name sym u links}

open Vive.C.Floating.Program (continueWith)
open Native.FloatingC.Flow (Point)
variable {old : Slots} {stack : List Machine.Continuation} {parents : List Saved}

abbrev next (u : Vive.C.TranslationUnit) := Vive.C.Floating.Program.step (resolve u.definitions)

theorem local_not_call {site : Vive.C.Floating.WorkerCall} (at_ : Point f.proc f.worker f.pcs pc) :
    f.worker.fetch (Vive.C.label pc) ≠ some (.call site) := by
  rcases at_ with ⟨_,_,_,block,rule,_⟩ | ⟨plan,at_⟩
  · cases rule <;> simp [block,Native.FloatingC.Flow.assignment,Native.FloatingC.Flow.branch]
    all_goals unfold Vive.C.Floating.importFragment; split <;> simp
  obtain ⟨_,_,_,block,rule,_⟩ := plan.points _ at_
  cases rule <;> simp [block,Native.FloatingC.Flow.assignment,Native.FloatingC.Flow.branch]

theorem local_step (at_ : Point f.proc f.worker f.pcs pc) :
    next u host (state f pc store parents) =
      continueWith f.worker parents (Worker.step f.worker host f.worker.address ⟨Vive.C.label pc, store⟩) := by
  simp only [next,state,Vive.C.Floating.Program.step]
  split <;> first | rfl | exact (local_not_call at_ ‹_›).elim

theorem local_move (valid : Active img f old pc s store) (held : Stack img f old stack parents n)
    (point : Point f.proc f.worker f.pcs pc) (model : Compatible img host choose) :
    Motion img policy choose mem (budget img f pc + n) (Frame f pc s) stack (next u host (state f pc store parents)) := by
  rw [local_step point]
  obtain ⟨_, acts, eq⟩ := model f valid.member
  have step := Flow.step_of (policy := policy) (m := mem) point valid.here acts
  rw [same_step eq] at step
  generalize Worker.step _ host _ _ = status at step ⊢
  cases step with
  | done ret here => exact pop ⟨valid.member, here, valid.retained⟩ held ret
  | next fetch edge source here =>
    refine .more (source.on_stack stack) (.live ⟨valid.member, here, valid.retained.move source⟩ held) ?_
    exact fun fwd => Nat.add_lt_add_right (drops fwd valid.member valid.here fetch edge) n

theorem call_step (fetch : b.Source) :
    next u host (state b.caller b.pc store parents) =
      Vive.C.Floating.Program.enter (resolve u.definitions b.call.site.symbol) b.call.site b.caller.worker store parents := by
  simp only [next, state, Vive.C.Floating.Program.step, target fetch]

theorem advance {img : Native.FloatingC.Group.Image p name sym u} (now : Situated img cost frame stack current) (model : Compatible img host choose) :
    Motion img policy choose mem cost frame stack (next u host current) := by
  cases now with
  | @live _ _ _ f pc store _ n active held =>
    rcases f.view.body.sites _ active.here.listed with point | open_
    · exact local_move active held point model
    · obtain ⟨r, hit⟩ := Option.isSome_iff_exists.mp open_.2
      obtain ⟨g, member, valid⟩ := img.calls f active.member _ active.here.listed _ hit
      let b : Bridge p u := ⟨f,pc,r,g⟩
      rw [call_step (b := b) hit]
      exact push (b := b) active held hit valid member

end ViveProofs.Renderer.Floating.Group
