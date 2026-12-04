-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Motion.Transfer
import ViveProofs.Renderer.Objects.Motion.Writes

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Slots Code Frame)
open Vive.C.Scalar (Invocation)
open Vive.C.Objects.Group (Route)

open Vive.C.Objects.Machine (put lookup test)
open Vive.C.Objects.Group (perform)
open Words (number)
variable {h : Body} {c : Code} {f : Frame} (p : Pair h c) (stack : Stack hk ck)

include stack in
private theorem go (ok : Ready h.code.worker.vars s cache (p.plan.need label)) :
    Together (.go ⟨h,cache⟩ ⟨label,s,m⟩ hk) (.go c ⟨p.plan.label label,s,m⟩ ck) :=
  .active p ok stack

include stack in
theorem matched (all : Catalog hot cold) (before : Ready h.code.worker.vars f.slots cache (p.plan.need f.label))
    (found : h.fetch f.label = some stmt) (old : Vive.C.Objects.Group.lookup c (p.plan.label f.label) = some raw)
    (rule : Matches p.plan h.code.worker.vars f.label stmt raw) :
    Together (step hot base ⟨h,cache⟩ f hk) (Vive.C.Objects.Group.step cold base c (mapped p f) ck) := by
  simp only [step,Vive.C.Objects.Group.step,mapped,found,old]
  cases rule with
  | same plain =>
    simp only [plain,ordinary,id_eq]
    exact common p all stack plain
  | finish => exact returned stack
  | call skip keep => exact invoked p all stack before skip keep
  | jump cover => exact go p stack (enough before cover)
  | @branch y n e cover =>
    simp only [perform,Vive.C.Objects.Machine.Block.eval,Active.code,id_eq,←p.vars]
    cases test h.code.worker.vars f.slots e with
    | none => exact .undefined
    | some ok =>
      cases ok
      · exact go p stack (enough before (cover n (by simp)))
      · exact go p stack (enough before (cover y (by simp)))
  | @assign dst expr next keep =>
    simp only [perform,Vive.C.Objects.Machine.Block.eval,Active.code,id_eq,←p.vars,bind,Option.bind]
    cases ev : expr.eval (lookup h.code.worker.vars f.slots) with
    | none => exact .undefined
    | some x =>
      dsimp only
      cases write : put h.code.worker.vars f.slots dst x.val with
      | none => exact .undefined
      | some t => exact go p stack (assign keep before ev write)
  | @reuse dst next memo have_ keep =>
    obtain ⟨v,seen,ev⟩ := (before.saved memo have_).value
    simp only [perform,Vive.C.Objects.Machine.Block.eval,Active.code,id_eq,←p.vars,Vive.C.Objects.Motion.load,ev,seen,number,bind,Option.bind]
    cases write : put h.code.worker.vars f.slots dst v.toNat with
    | none => exact .undefined
    | some t => exact go p stack (assign keep before ev write)

end ViveProofs.Renderer.Objects.Motion
