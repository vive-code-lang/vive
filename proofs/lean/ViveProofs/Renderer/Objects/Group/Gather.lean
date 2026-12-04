-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Placing
import Vive.Core.Native.ObjectC.Locals.Inheritance
import Vive.Core.Reference.FrameOccupancy.Composition
import ViveProofs.Renderer.Views.Lists

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Machine (inherit)
open ObjectC.Machine (Match InitialCells Cells)
open FrameOccupancy.Composition (Inputs)
variable {p : Checked} {u : C.TranslationUnit} {f g : Member p u} {site : C.Objects.Group.Invocation} {req xs : List Nat}
variable (e : Edge f g req site xs y n) {s : Slots} {c : Cells} {a : Native.Argument} {j : Nat}

private theorem prepared (in_ : Inputs rs g.proc.decl (Transfers.enter s e.plan))
    (st : Match (f.scope req) base m s c) (h : e.plan[j]? = some a) :
    (route a).pass c = some c[a.slot]! := by
  obtain ⟨_,bound,pos⟩ := e.fit h
  have lim : a.slot < c.size := by rw [st.size]; exact bound
  unfold C.Objects.Group.Route.pass route
  cases pass : a.writes
  · have arg := pos pass
    cases found : g.proc.decl.args[j]? with
    | none => simp [found] at arg
    | some val =>
      have yes := in_.present j _ found
      rw [e.read h] at yes
      have here : s[a.slot]!.isSome = true := yes.trans (by simpa [found] using arg)
      obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp here
      rw [CallInventory.value_eq_join] at hit
      obtain ⟨d,ok,_⟩ := st.has bound (Option.join_eq_some.mp hit)
      simp [getElem!_def,ok]
  · simp only [getElem?_pos c a.slot lim,getElem!_pos c a.slot lim,if_true]

theorem gather (in_ : Inputs rs g.proc.decl (Transfers.enter s e.plan)) (st : Match (f.scope req) base m s c)
    (held : ObjectC.Locals.Frozen (f.scope req) c outer pins) :
    ∃ args, C.Objects.Group.gather c (e.plan.map route) = some args ∧
      InitialCells g.worker.worker.params.length (g.scope req) base m (Transfers.enter s e.plan) (inherit args) ∧
      ObjectC.Locals.Frozen (g.scope req) (inherit args) (c :: outer) (guards g.anchors 0) := by
  let get := fun r : C.Objects.Group.Route => c[r.slot]!
  let args := ((e.plan.map route).map get).toArray
  have ready : (e.plan.map route).mapM (C.Objects.Group.Route.pass c) = some ((e.plan.map route).map get) := by
    apply Renderer.Views.mapValues
    intro r h
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
    exact prepared e in_ st slot
  have store : InitialCells g.worker.worker.params.length (g.scope req) base m (Transfers.enter s e.plan) args := by
    refine ⟨by simp [Transfers.enter,e.size],by simp [args,e.size],Nat.le_refl _,?_⟩
    intro i v _ found
    simp only [Transfers.enter,List.getElem?_toArray,List.getElem?_map] at found
    obtain ⟨a,loc,item⟩ := Option.map_eq_some'.mp found
    simp only [Transfers.read,e.direct loc,CallInventory.value_eq_join] at item
    obtain ⟨d,hit,kept⟩ := st.has (e.fit loc).2.1 (Option.join_eq_some.mp item)
    refine ⟨d,by simp [args,loc,route,get,getElem!_def,hit],?_⟩
    rw [←(e.fit loc).1]
    exact kept
  refine ⟨args,by rw [C.Objects.Group.gather,ready]; rfl,ObjectC.Locals.stored store,?_⟩
  intro j p supplied
  obtain ⟨old,passed,rfl⟩ := ObjectC.Locals.raised supplied
  have here := Option.join_eq_some.mp passed
  simp only [args,List.getElem?_toArray,List.map_map,List.getElem?_map] at here
  obtain ⟨a,pos,hit⟩ := Option.map_eq_some'.mp here
  change c[a.slot]! = some (.loan old) at hit
  have inside : a.slot < c.size := by rw [st.size]; exact (e.fit pos).2.1
  have present : c[a.slot]?.join = some (.loan old) := by simpa [inside,getElem!_def] using hit
  obtain ⟨⟨t,ty⟩,_,info⟩ := held _ _ present
  exact ⟨⟨t,(e.fit pos).1.symm.trans ty⟩,(fun h => by cases h),info⟩

end ViveProofs.Renderer.Objects.Group
