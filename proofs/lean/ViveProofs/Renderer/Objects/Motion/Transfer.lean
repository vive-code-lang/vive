-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Motion.States

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Slots Code Frame)
open Vive.C.Objects.Group (Invocation)
open Vive.C.Objects.Group (Route)

open Vive.C.Objects.Group (perform invoke routes gather)
variable {h : Body} {c : Code} (p : Pair h c) {site : Invocation} {s : Slots}
variable (all : Catalog hot cold) (stack : Stack hk ck)

private theorem modes : routes vars formals (p.plan.call site) = routes vars formals site := rfl

private theorem refusal : (p.plan.call site).refusal = p.plan.label site.refusal := by
  cases seen : site.preflight <;> simp [Vive.C.Views.Call.Site.refusal,Plan.call,seen]

private theorem rejected {get : Vive.C.Scalar.Lookup} : (p.plan.call site).rejected get = site.rejected get := by
  cases seen : site.preflight <;> simp [Vive.C.Views.Call.Site.rejected,Plan.call,seen]

include all stack in
theorem invoked (held : Ready h.code.worker.vars s cache (p.plan.need l))
    (skip : (p.plan.need l).covers (p.plan.need site.refusal))
    (keep : ∀ flag, Lends h.code.worker.vars site (p.plan.need l) (p.plan.need (site.exit flag))) :
    Together ((invoke Active.code (dispatch hot) ⟨h,cache⟩ s m hk site handled).getD .undefined)
      ((invoke id cold c s m ck (p.plan.call site) handled).getD .undefined) := by
  have sym : (p.plan.call site).symbol = site.symbol := rfl
  have at_ := all site.symbol
  simp only [invoke,dispatch,sym,id_eq,Active.code,←p.vars,rejected p,refusal p]
  cases site.rejected (Vive.C.Objects.Machine.lookup h.code.worker.vars s) with
  | none => exact .undefined
  | some flag =>
    cases flag
    case true => exact .active p (enough held skip) stack
    simp only [Bool.false_eq_true,↓reduceIte,bind,Option.bind,pure]
    generalize hot site.symbol = a, cold site.symbol = b at at_ ⊢
    cases at_ with
    | absent => exact .undefined
    | @some ch cc pair =>
      simp only [Option.map_some',bind,Option.bind,modes p,Active.code,open_,←p.vars,←pair.params]
      cases made : routes h.code.worker.vars ch.code.worker.params site with
      | none => exact .undefined
      | some rs =>
        dsimp only
        cases gather h.code.worker.vars s rs with
        | none => exact .undefined
        | some args =>
          apply first pair
          exact .waiting p (fun ok _ => lends held (keep ok) made) stack

include stack in
private theorem advanced (same : p.plan = ordinary) :
    Together (Vive.C.Objects.Group.update ⟨h,cache⟩ hk st) (Vive.C.Objects.Group.update c ck st) := by
  cases st with
  | undefined => exact .undefined
  | fault => exact unwound stack
  | returned _ _ _ => exact returned stack
  | running f =>
    have next : mapped p f = f := by simp [mapped,same,ordinary]
    have ok : Ready h.code.worker.vars f.slots cache (p.plan.need f.label) := by rw [same]; exact empty
    simpa only [next,Vive.C.Objects.Group.update] using Together.active p ok stack

include all stack in
theorem common (same : p.plan = ordinary) :
    Together (perform Active.code (dispatch hot) base ⟨h,cache⟩ f hk (some stmt))
      (perform id cold base c f ck (some stmt)) := by
  cases stmt with
  | atom op =>
    simp only [perform,Active.code,id_eq,p.vars]
    exact advanced p stack same
  | fault => exact unwound stack
  | call site handles =>
    have ok : Ready h.code.worker.vars f.slots cache (p.plan.need f.label) := by rw [same]; exact empty
    have keep : ∀ flag, Lends h.code.worker.vars site (p.plan.need f.label) (p.plan.need (site.exit flag)) := by
      simp [Lends,Retains,same,ordinary]
    have skip : (p.plan.need f.label).covers (p.plan.need site.refusal) := by simp [Vive.C.Scalar.Motion.Need.covers,same,ordinary]
    have eq : p.plan.call site = site := by cases site; simp [Plan.call,same,ordinary]
    simpa only [perform,eq] using invoked (handled := handles) p all stack ok skip keep
  | product move label =>
    simp only [perform]
    cases Vive.C.Objects.Group.product move f.slots with
    | none => exact .undefined
    | some s => exact advanced (st := .running ⟨label,s,f.heap⟩) p stack same
  | local_ b =>
    have ss : hk.map Vive.C.Objects.Group.Saved.slots = ck.map Vive.C.Objects.Group.Saved.slots := stack.slots
    simp only [perform,Active.code,id_eq,p.vars,ss]
    cases b.eval c.worker.vars f.slots (ck.map Vive.C.Objects.Group.Saved.slots) base f.heap with
    | none => exact .undefined
    | some t => exact advanced (st := .running t) p stack same

end ViveProofs.Renderer.Objects.Motion
