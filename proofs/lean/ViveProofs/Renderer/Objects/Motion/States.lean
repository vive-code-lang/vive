-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Motion.Calls

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Slots Code Frame)
open Vive.C.Objects.Group (Invocation)
open Vive.C.Objects.Group (Route)

abbrev Cold := Vive.C.Objects.Group.Next
abbrev Parent := Vive.C.Objects.Group.Saved
abbrev Waiting (p : Pair h c) (cache : Cache) (s : Slots) (site : Invocation) (rs : List Route) :=
  ∀ ok ret, Ready h.code.worker.vars (Vive.C.Objects.Group.restore s ret rs) cache (p.plan.need (site.exit ok))

inductive Stack : List Saved → List Parent → Prop where
  | root : Stack [] []
  | waiting (p : Pair h c) (pass : Waiting p cache s site rs) (tail : Stack hk ck) :
      Stack (⟨⟨h,cache⟩,s,rs,site,handles⟩::hk) (⟨c,s,rs,p.plan.call site,handles⟩::ck)

theorem Stack.slots (t : Stack hk ck) : hk.map (·.slots) = ck.map (·.slots) := by
  induction t with
  | root => rfl
  | waiting _ _ _ ih => exact congrArg (_ :: ·) ih

def mapped (p : Pair h c) (f : Frame) := {f with label := p.plan.label f.label}

inductive Together : Next → Cold → Prop where
  | fault : Together (.fault s m) (.fault s m)
  | undefined : Together .undefined .undefined
  | returned : Together (.returned ok slots m) (.returned ok slots m)
  | active {f : Frame} (p : Pair h c) (held : Ready h.code.worker.vars f.slots cache (p.plan.need f.label))
      (stack : Stack hk ck) : Together (.go ⟨h,cache⟩ f hk) (.go c (mapped p f) ck)

theorem first (p : Pair h c) (stack : Stack hk ck) :
    Together (.go (open_ h) (Vive.C.Objects.Machine.initial h.code args m) hk)
      (.go c (Vive.C.Objects.Machine.initial c args m) ck) := by
  have hot : Ready h.code.worker.vars (Vive.C.Objects.Machine.initial h.code args m).slots [] (p.plan.need h.code.worker.entry) := by
    rw [p.initial]
    exact empty
  have eq : mapped p (Vive.C.Objects.Machine.initial h.code args m) = Vive.C.Objects.Machine.initial c args m := by
    simp [mapped,Vive.C.Objects.Machine.initial,p.entry,p.locals]
  rw [←eq]
  exact .active p hot stack

theorem initial (match_ : Catalog hot cold) :
    Together (start hot sym args m) (Vive.C.Objects.Group.start cold sym args m) := by
  unfold start Vive.C.Objects.Group.start Vive.C.Objects.Group.begin_ dispatch
  have at_ := match_ sym
  generalize hot sym = h, cold sym = c at at_ ⊢
  cases at_ with
  | absent => exact .undefined
  | some p => exact first p .root

theorem continuation (plan : Plan) (site : Invocation) (ok : Bool) :
    (plan.call site).exit ok = plan.label (site.exit ok) := by cases ok <;> rfl

theorem returned (stack : Stack hk ck) :
    Together (Vive.C.Objects.Group.leave flag s m hk) (Vive.C.Objects.Group.leave flag s m ck) := by
  cases stack with
  | root => exact .returned
  | waiting p pass tail =>
    simp only [Vive.C.Objects.Group.leave,continuation]
    exact .active p (pass _ _) tail

theorem unwound (stack : Stack hk ck) :
    Together (Vive.C.Objects.Group.unwind s m hk) (Vive.C.Objects.Group.unwind s m ck) := by
  induction stack generalizing s with
  | root => exact .fault
  | waiting p pass rest ih =>
    simp only [Vive.C.Objects.Group.unwind]
    split
    · exact ih
    · exact returned (.waiting p pass rest)

end ViveProofs.Renderer.Objects.Motion
