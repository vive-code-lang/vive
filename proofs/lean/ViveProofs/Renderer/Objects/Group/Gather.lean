-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Passing
import Vive.Core.Native.ObjectC.Locals.Inheritance
import ViveProofs.Renderer.Views.Lists

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Group (childView)
open ObjectC.Machine (Match Holds Live Cells)
open Renderer.Views.Group (Windows)
variable {p : Checked} {u : C.TranslationUnit} {f g : Member p u} {site : C.Objects.Group.Invocation}
variable {req : ObjectC.Machine.Requirements} {xs : List Nat} {ws : List CallWindow} (e : Edge f g req site xs ws y n)
variable {s : Slots} {c : Cells} {a : Native.Argument} {j : Nat}
open ObjectC.Machine (InitialCells)
open C.Objects.Machine (inherit)
open FrameOccupancy.Composition (Inputs)

def sent (tab : Plan) (routes : List C.Objects.Group.Route) (i : Nat) :=
  ∃ j, needs tab 0 j ∧ (routes[j]?).map (·.slot) = some i

theorem sent_arg : sent g.anchors e.destinations i ↔
    ∃ j a, needs g.anchors 0 j ∧ e.plan[j]? = some a ∧ a.slot = i := by
  simp [sent,Edge.destinations,route,Option.map_eq_some']

theorem gather (in_ : Inputs rs g.proc.decl (Transfers.enter s e.plan)) (ready : Windows s xs ws)
    (valid : Transfers.Guards s e.plan) (st : Match (f.scope req) base m s c)
    (held : ObjectC.Locals.Frozen upper (needs f.anchors pc) (f.scope req) c outer pins)
    (read : receives (f.scope req) f.anchors g.anchors pc y n e.plan g.proc.code) :
    ∃ args, C.Objects.Group.gather f.worker.worker.vars c e.destinations = some args ∧
      InitialCells g.worker.worker.params.length (g.scope req) base m (Transfers.enter s e.plan) (inherit args) ∧
      ObjectC.Locals.Frozen (sent g.anchors e.destinations) (needs g.anchors 0) (g.scope req) (inherit args) (c :: outer) (guards g.anchors 0) := by
  let transfer := C.Objects.Group.Route.pass (f.scope req).vars c
  let val := fun r => (transfer r).getD none
  let args := (e.destinations.map val).toArray
  have cells {j : Nat} {a} (pos : e.plan[j]? = some a) :
      Supplied (f.scope req) base m s c a (val (route (f.scope req) a)) := by
    obtain ⟨item,ok⟩ := supply e in_ ready valid st pos
    simpa [val,transfer,ok.1] using ok
  have made : e.destinations.mapM transfer = some (e.destinations.map val) := by
    apply Renderer.Views.mapValues
    intro r h
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
    exact (cells slot).1
  have store : InitialCells g.worker.worker.params.length (g.scope req) base m (Transfers.enter s e.plan) args := by
    refine ⟨by simp [Transfers.enter,e.size],by simp [args,Edge.destinations,e.size],Nat.le_refl _,?_⟩
    intro i v _ found
    simp only [Transfers.enter,List.getElem?_toArray,List.getElem?_map] at found
    obtain ⟨a,loc,item⟩ := Option.map_eq_some'.mp found
    obtain ⟨d,hit,kept⟩ := (cells loc).2.1 _ item
    refine ⟨d,by simp [args,Edge.destinations,loc,hit],?_⟩
    rw [←(e.fit loc).1]
    exact kept
  refine ⟨args,?_,ObjectC.Locals.stored store,?_⟩
  · change (e.destinations.mapM transfer).map _ = _
    rw [made]; rfl
  intro j p supplied
  obtain ⟨old,passed,rfl⟩ := ObjectC.Locals.raised supplied
  have here := Option.join_eq_some.mp passed
  simp only [args,Edge.destinations,List.getElem?_toArray,List.map_map,List.getElem?_map] at here
  obtain ⟨a,pos,hit⟩ := Option.map_eq_some'.mp here
  have supplied_ := (cells pos).2.2 _ hit
  obtain ⟨ty,info⟩ := held _ _ supplied_
  refine ⟨by rwa [←(e.fit pos).1],fun live => ?_⟩
  have pass := (read (a,j) (List.mem_zipIdx_iff_getElem?.mpr pos) ty).1 live
  exact ⟨.inherited supplied_ ((sent_arg e).mpr ⟨j,a,live,pos,rfl⟩),(info pass).2⟩

end ViveProofs.Renderer.Objects.Group
