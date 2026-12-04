-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Arguments

/-! The adapter returns exactly its promised source words. Its staged
    cells contain scalar values, so a callee-local address cannot
    escape into the byte caller. -/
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

abbrev result (s : Slots) (reply : C.Scalar.Foreign.Reply) := produce (profile b) (actuals s xs) reply
abbrev remote (store : C.Scalar.Store) := C.Views.Provider.values b.routes.length store
abbrev Posted (s : Slots) (reply : C.Scalar.Foreign.Reply) := Hosted.Outgoing (profile b) reply.ok (result b s reply)

theorem size : (result b s reply).size = b.routes.length := by
  simp only [result,produce,Array.size_ofFn]
  exact b.copies.2.1.symm

theorem value_at (inside : j < n) : (C.Views.Provider.values n store)[j]! = (C.Scalar.Foreign.read store j).map C.Views.Value.word := by
  simp [C.Views.Provider.values,inside,getElem!_pos]

theorem no_loan (j k : Nat) (x : UInt64) (inside : j < b.routes.length) :
    (remote b store)[j]! ≠ some (.loan (some k) x) := by
  rw [value_at inside]
  cases C.Scalar.Foreign.read store j <;> simp

theorem no_view (inside : j < b.routes.length) : (remote b store)[j]! ≠ some (.view d) := by
  rw [value_at inside]
  cases C.Scalar.Foreign.read store j <;> simp

theorem input_returned (pos : (profile b)[j]? = some port) (ret : (result b s reply)[j]! = some v)
    (initial : port.initial) : (actuals s xs)[j]! = some v := by
  have h := Hosted.produced_at (s := actuals s xs) (reply := reply) pos
  rw [ret,if_pos initial] at h
  split at h
  · exact h.symm
  · contradiction

variable (out : Posted b s reply store)
include out

theorem output_at (pos : (profile b)[j]? = some port) (ret : (result b s reply)[j]! = some v) :
    ∃ x, v = .word x ∧ (remote b store)[j]! = some (.word x) := by
  have use_ : port.live reply.ok := by
    apply Classical.byContradiction
    intro bad
    have h := Hosted.produced_at (s := actuals s xs) (reply := reply) pos
    rw [ret,if_neg bad] at h
    contradiction
  obtain ⟨_,old,send⟩ := out j port pos
  obtain ⟨x,rfl,val⟩ := send use_
  have ix : j < b.routes.length := by rw [b.copies.2.1]; exact (List.getElem?_eq_some_iff.mp pos).1
  exact ⟨x,Option.some.inj (ret.symm.trans val),by rw [value_at ix,Hosted.read_value old]; rfl⟩

theorem parameters : Typed.Parameters p.records b.adapter.proc.decl (b.adapter.proc.decl.liveOnExit reply.ok) (result b s reply) := by
  intro j a pos
  have word : a.ty = .word := by simpa using List.all_eq_true.mp b.adapter.direct.1 a (List.mem_of_getElem? pos)
  let port := Port.of b.adapter.proc.decl a
  have hit : (profile b)[j]? = some port := Hosted.port_find pos
  have same : port.live reply.ok = b.adapter.proc.decl.liveOnExit reply.ok a := by cases reply.ok <;> rfl
  rw [word,←same]
  by_cases used : port.live reply.ok
  · obtain ⟨_,_,send⟩ := out j port hit
    obtain ⟨x,_,eq⟩ := send used
    rw [used,eq]
    exact .live .word
  · have no : port.live reply.ok = false := Bool.eq_false_iff.mpr used
    have none_ := Hosted.produced_at (s := actuals s xs) (reply := reply) hit
    rw [if_neg used] at none_
    rw [no,none_]
    exact .vacant

end ViveProofs.Renderer.Views.Providers
