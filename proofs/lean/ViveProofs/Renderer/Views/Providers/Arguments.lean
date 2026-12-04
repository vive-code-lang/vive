-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Providers.Routing
import ViveProofs.Renderer.Hosted.Dispatch
import ViveProofs.Renderer.Hosted.Adapter
import ViveProofs.Renderer.Views.Group.States

/-! Each typed word argument is taken from its specified slot in
    the byte worker and supplied to the actual staged adapter. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Core.Reference Native.ViewC.Providers
open Core.Native.ScalarC.Hosted (ports Port Writes produce)
open SlotTransfer (actuals)
open FrameOccupancy.Composition (Inputs)
open C.Views.Provider (cells loaded)
open C.Views.Call (Route)
variable {p : Checked} {ds texts : List String} {f : Native.ViewC.Group.Member p texts}
  {s : Slots} {c : C.Views.Slots} {m : Memory} {i j : Nat} {r : Route}
variable (b : Binding reg ds f loc q xs y n)

abbrev profile := ports b.adapter.proc.decl
abbrev Frame (s : Slots) := Inputs p.records b.adapter.proc.decl (actuals s xs)

theorem source_slot (has : b.routes[j]? = some r) : xs[j]? = some r.slot := by
  simp [←b.copies.1,has]

theorem copies_at (has : b.routes[j]? = some r) : Copies f.worker.vars.length b.routes (profile b) (r,j) :=
  b.copies.2.2 (r,j) (List.mem_zipIdx_iff_getElem?.mpr has)

theorem route_of (h : (profile b)[j]? = some port) : ∃ r, b.routes[j]? = some r := by
  have inside : j < b.routes.length := by rw [b.copies.2.1]; exact (List.getElem?_eq_some_iff.mp h).1
  exact ⟨_,List.getElem?_eq_getElem inside⟩

theorem port_of (has : b.routes[j]? = some r) : ∃ port, (profile b)[j]? = some port := by
  have inside : j < (profile b).length := by rw [←b.copies.2.1]; exact (List.getElem?_eq_some_iff.mp has).1
  exact ⟨_,List.getElem?_eq_getElem inside⟩

variable (st : FrameStore f.worker m s c) (frame : Frame b s)
include st frame

theorem live (has : b.routes[j]? = some r) (port_ : (profile b)[j]? = some port) (input : port.initial) :
    ∃ x, (actuals s xs)[j]! = some (.word x) ∧ C.Views.readWord c r.slot = some x := by
  unfold profile ports at port_
  rw [List.getElem?_map] at port_
  obtain ⟨arg,pos,rfl⟩ := Option.map_eq_some'.mp port_
  obtain ⟨v,held,shape⟩ := frame.stored j arg pos input
  have word : arg.ty = .word := by simpa using List.all_eq_true.mp b.adapter.direct.1 arg (List.mem_of_getElem? pos)
  rw [word] at shape
  cases shape
  rename_i x
  refine ⟨x,held,?_⟩
  have inside : r.slot < s.size := st.inside (copies_at b has).2.1
  rw [CallInventory.value_eq_join,SlotTransfer.actuals_slot (source_slot b has) inside] at held
  have read : readArg s (.reg r.slot) = .ok x := by
    simp only [readArg,liveAt,held,pure,Except.pure,bind,Except.bind]
  exact st.word read (.inr (C.Views.Call.addressable b.placed (List.mem_of_getElem? has)))

theorem incoming : Hosted.Incoming (profile b) (actuals s xs) (cells c b.routes) := by
  intro j port found
  obtain ⟨r,has⟩ := route_of b found
  refine ⟨(C.Views.readWord c r.slot).map (fun x => (x.toNat : Int)),?_,?_⟩
  · simp [cells,has,C.Views.Provider.cell]
  intro init
  obtain ⟨x,val,read⟩ := live b st frame has found init
  exact ⟨x,by rw [read]; rfl,val⟩

theorem supplied : loaded c b.routes := by
  intro r mem
  obtain ⟨j,has⟩ := List.getElem?_of_mem mem
  have fit := copies_at b has
  refine ⟨fit.1,?_⟩
  by_cases pointer : r.writes
  · exact .inl pointer
  right
  obtain ⟨port,pos⟩ := port_of b has
  have yes : port.initial := by
    have rule_ := fit.2.2
    rw [if_neg pointer,pos] at rule_
    exact rule_.2
  obtain ⟨x,_,read⟩ := live b st frame has pos yes
  rw [read]
  rfl

end ViveProofs.Renderer.Views.Providers
