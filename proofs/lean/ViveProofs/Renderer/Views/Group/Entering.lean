-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Passing
import ViveProofs.Renderer.Views.Lists

/-! Each formal position receives the corresponding logical value.
    A callee obtains at most its caller's writable byte coordinates. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Call (Site Route)
open FrameOccupancy.Composition (Inputs)
variable {p : Checked} {texts : List String} {f g : Member p texts}
variable {site : Site} {xs : List Nat} {ws : List CallWindow} {yes no : Nat}
variable {s : Reference.Slots} {m : Memory} {c : C.Views.Slots}
variable (b : Bridge f g site xs ws yes no)

theorem gather (pins : Loans.Pinned f.worker label c) (input : Inputs rs g.proc.decl (Transfers.enter s b.plan)) (ready : Windows s xs ws)
    (accepted : Transfers.Guards s b.plan) (st : Storage f.worker.vars.length m s c) :
    ∃ args, C.Views.Call.gather f.worker.vars c m.regions b.routes = some args ∧
      Storage g.worker.params.length m (Transfers.enter s b.plan) args ∧
      Within (footprint g.worker.params args) (footprint f.worker.vars c) := by
  let transfer := Route.pass f.worker.vars c m.regions
  let val := fun r => (transfer r).getD none
  let args := (b.routes.map val).toArray
  have all : b.routes.mapM transfer = some (b.routes.map val) := by
    apply mapValues
    intro r mem
    obtain ⟨j,route⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨a,pos,_⟩ := origin b route
    obtain ⟨u,ok,_⟩ := pass b pins input ready accepted st pos route
    simp [val,transfer,ok]
  have cells {j : Nat} {a r} (pos : b.plan[j]? = some a) (route : b.routes[j]? = some r) :
      Corresponds m (Transfers.read s a) (val r) ∧ (editable g.worker.params j → Covered (footprint f.worker.vars c) (val r)) := by
    obtain ⟨u,ok,properties⟩ := pass b pins input ready accepted st pos route
    simpa [val,transfer,ok] using properties
  refine ⟨args,?_,?_,?_⟩
  · change (b.routes.mapM transfer).map _ = _
    rw [all]; rfl
  · refine ⟨by simp [Transfers.enter,size b],by simp [args,←b.binds.1,size b],?_⟩
    intro j v found
    simp only [Transfers.enter,List.getElem?_toArray,List.getElem?_map] at found
    obtain ⟨a,pos,value⟩ := Option.map_eq_some'.mp found
    obtain ⟨r,route,_⟩ := partner b pos
    obtain ⟨u,equal,held⟩ := (cells pos route).1 v value
    exact ⟨u,by simp [args,route,equal],held⟩
  · rintro outer k ⟨j,d,mode,found,hit⟩
    simp only [args,List.getElem?_toArray,List.getElem?_map] at found
    obtain ⟨r,route,value⟩ := Option.map_eq_some'.mp found
    obtain ⟨a,pos,_⟩ := origin b route
    exact (cells pos route).2 mode d value _ _ hit

end ViveProofs.Renderer.Views.Group
