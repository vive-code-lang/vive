-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Preflight
import Vive.Core.Native.ObjectC.Machine.Supply
import Vive.Core.Reference.FrameOccupancy.Composition.Contract
import ViveProofs.Renderer.Views.Group.Projection

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Group (childView)
open ObjectC.Machine (Match Holds Live Cells)
open Renderer.Views.Group (Windows)
variable {p : Checked} {u : C.TranslationUnit} {f g : Member p u} {site : C.Objects.Group.Invocation}
variable {req : ObjectC.Machine.Requirements} {xs : List Nat} {ws : List CallWindow} (e : Edge f g req site xs ws y n)
variable {s : Slots} {c : Cells} {a : Native.Argument} {j : Nat}
open FrameOccupancy.Composition (Inputs)
open C.Objects.Group (Route)
open C.Objects.Machine (Datum)
open ObjectC (logical)

open Renderer.Views.Group (projected)

private theorem child (v : C.Objects.View) (d : Live rs base m v stride) (i n : UInt64)
    (fit : i.toNat + n.toNat ≤ v.length.toNat) :
    logical (childView v i n stride) = projected (logical v) i n stride ∧ Live rs base m (childView v i n stride) stride := by
  obtain ⟨where_,_,other⟩ := d.resident.valid
  have size := d.resident.bound
  have lim := d.resident.extent
  have bound := Nat.mul_le_mul_right stride fit
  rw [Nat.add_mul] at bound
  have same : logical (childView v i n stride) = projected (logical v) i n stride := by
    by_cases z : n = 0
    · simp [childView,z,logical,projected]
    · have nz : n.toNat ≠ 0 := fun h => z (UInt64.toNat_inj.mp h)
      simp [childView,z,nz,logical,projected]
      exact Nat.mod_eq_of_lt (by omega)
  refine ⟨same,d.derived rfl ?_⟩
  rw [same]
  simp only [Interleaving.valid,ByteView.extent_eq,Nat.mul_one,projected,logical,ByteRegion.get_stored]
  refine ⟨where_,?_,?_⟩
  · split <;> omega
  · exact other

private theorem plain (in_ : Inputs rs g.proc.decl (Transfers.enter s e.plan))
    (st : Match (f.scope req) base m s c) (h : e.plan[j]? = some a) (win : a.window = none) :
    (route (f.scope req) a).pass (f.scope req).vars c = some c[a.slot]! := by
  obtain ⟨_,bound,_,pos⟩ := e.fit h
  have lim : a.slot < c.size := by rw [st.size]; exact bound
  simp only [Route.pass,route,win,Option.bind]
  cases pass : a.writes
  · have arg := pos pass
    cases found : g.proc.decl.args[j]? with
    | none => simp [found] at arg
    | some val =>
      have yes := in_.present j _ found
      simp only [Transfers.enter,List.getElem?_toArray,List.getElem?_map,h,Option.map_some',Transfers.read,win,Option.join] at yes
      have here : s[a.slot]!.isSome = true := yes.trans (by simpa [found] using arg)
      obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp here
      rw [CallInventory.value_eq_join] at hit
      obtain ⟨d,ok,_⟩ := st.has bound (Option.join_eq_some.mp hit)
      simp [getElem!_def,ok]
  · simp only [getElem?_pos c a.slot lim,getElem!_pos c a.slot lim,if_true]

def Supplied (ctx : ObjectC.Machine.Scope) (base : C.Objects.Machine.Bases) (m : Memory) (s : Slots) (c : Cells)
    (a : Native.Argument) (u : Option Datum) :=
  (route ctx a).pass ctx.vars c = some u ∧
  (∀ v, Transfers.read s a = some v → ∃ x, u = some x ∧ Holds ctx.alignments base m (ctx.kind a.slot) v x) ∧
  (∀ loc, u = some (.loan loc) → c[a.slot]?.join = some (.loan loc))

theorem supply_window (e : Placement ctx site xs ws) (ready : Windows s xs ws)
    (valid : Transfers.Guards s e.plan) (st : WindowCells ctx base m s c)
    (pos : e.plan[j]? = some a) (win : a.window = some pair) :
    ∃ t d, (route ctx a).window = some t ∧
      (route ctx a).pass ctx.vars c = some (some (.descriptor d)) ∧
      Transfers.read s a = some (.byteView (logical d)) ∧
      Holds ctx.alignments base m (ctx.kind a.slot) (.byteView (logical d)) (.descriptor d) := by
  obtain ⟨w,_⟩ := pair
  obtain ⟨kind,t,here,home,first,len,width⟩ := e.window pos win
  obtain ⟨_,i,n,seen,off,count,room,range_⟩ := e.accepts pos win ready.1 ready.2 valid
  obtain ⟨d,rfl,live,view⟩ := st.view seen kind home
  have arg := ObjectC.Machine.Eval.word (base := fun _ => 0) (st.arg off first)
  have small := ObjectC.Machine.Eval.word (base := fun _ => 0) (st.arg count len)
  obtain ⟨same,next⟩ := child d live i n (by simp only [logical] at room range_; omega)
  refine ⟨t,childView d i n w.stride,here,by simp [Route.pass,here,view,arg,small,width],?_,?_⟩
  · simp [same,Transfers.read,win,seen,off,count,projected,Except.toOption]
  · rw [kind]
    exact .view next

/-- On a successful preflight the child read at the actual argument
    position denotes the same live view as the prepared reference frame. -/
theorem projection {f : ObjectC.Group.WorkerLayout p u} (call : WindowCall f symbol pc) (ready : Windows s call.xs call.ws)
    (valid : Transfers.Guards s call.placed.plan) (st : WindowCells (ObjectC.Machine.scope f.proc p.records f.worker) base m s c)
    (used : w ∈ call.ws) :
    let ctx := ObjectC.Machine.scope f.proc p.records f.worker
    ∃ a t d pointer, call.site.args[w.position]? = some (.child pointer a.ty.isExclusiveView t) ∧
      (route ctx a).window = some t ∧
      (route ctx a).pass ctx.vars c = some (some (.descriptor d)) ∧
      (Transfers.enter s call.placed.plan)[w.position]? = some (some (.byteView (logical d))) ∧
      Holds ctx.alignments base m (ctx.kind a.slot) (.byteView (logical d)) (.descriptor d) := by
  obtain ⟨a,mem,_,win⟩ := call.placed.input.cover ready.1 used (ready.2 w used).1
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,rfl,_⟩ := call.placed.input.window pos win
  obtain ⟨t,d,at_,pass,read,held⟩ := supply_window call.placed ready valid st pos win
  have mode := congrArg (fun xs => xs[w.position]?) call.operands
  simp only [List.getElem?_map,pos,Option.map_some'] at mode
  rw [at_] at mode
  obtain ⟨arg,found,what⟩ := Option.map_eq_some'.mp mode
  cases arg <;> simp [typedChild] at what
  obtain ⟨rfl,rfl⟩ := what
  exact ⟨a,_,d,_,found,at_,pass,by simp [Transfers.enter,pos,read],held⟩

/-- Each incoming operand denotes its exact source value, with a
    separately live address and parent-relative extent for a literal. -/
theorem supply (in_ : Inputs rs g.proc.decl (Transfers.enter s e.plan)) (ready : Windows s xs ws)
    (valid : Transfers.Guards s e.plan) (st : Match (f.scope req) base m s c) (pos : e.plan[j]? = some a) :
    ∃ item, Supplied (f.scope req) base m s c a item := by
  cases win : a.window with
  | none =>
    refine ⟨_,plain e in_ st pos win,?_,?_⟩
    · intro v h
      simp only [Transfers.read,win,CallInventory.value_eq_join] at h
      obtain ⟨d,hit,kept⟩ := st.has (e.fit pos).2.1 (Option.join_eq_some.mp h)
      exact ⟨d,by simp [getElem!_def,hit],kept⟩
    · intro loc h
      have inside : a.slot < c.size := by rw [st.size]; exact (e.fit pos).2.1
      simpa [inside,getElem!_def] using h
  | some _ =>
    obtain ⟨_,d,_,pass,read,held⟩ := supply_window e.placement ready valid (windowCells st) pos win
    refine ⟨some (.descriptor d),pass,?_,by simp⟩
    intro v hit
    cases Option.some.inj (read.symm.trans hit)
    exact ⟨_,rfl,held⟩

end ViveProofs.Renderer.Objects.Group
