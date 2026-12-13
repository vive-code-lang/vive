-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Ambient.Frame
import Vive.Core.Native.ViewC.Ambient.Routing
import ViveProofs.Renderer.Views.Projection.Return
import ViveProofs.Renderer.Floating.Hosted.Numeric

/-! Transport the actual typed integer objects between the mixed
    view frame and the numerical handler. The carrier width follows
    from the parsed declaration and the source parameter role. -/
namespace ViveProofs.Renderer.Views.Ambient
open Vive Core Native Reference
open ViewC.Ambient
open C.Views.Ambient (cells values parameters)
open FloatingC.Ambient (Leaf)
open Renderer.Floating (representation)
open Renderer.Floating.Flow (Carries)
open Renderer.Floating.Wiring (Cells)
open FrameOccupancy.Composition (Inputs)
open Renderer.Floating.Ambient.Leaves (at_slot count carrier_at exists_wire representation_box)
open Reference.Ambient (box typeOf)
open C.Floating.Ambient (storage)
open FrameOccupancy.Composition (Shaped layout)
open IEEE.Ambient (Port)

variable {p : Checked} {u : C.TranslationUnit} {name sym : String}
variable (a : Leaf p u.definitions name sym) {m : Memory} {args : Reference.Slots} {c : C.Views.Slots}

abbrev route := Native.FloatingC.Hosted.Leaf.numeric (u := u) a

private theorem boxed {t : Port} {x : UInt64} (fit : x.toNat < 2^t.width) : Holds m (box t x) (.word x) := by
  cases t with
  | word => exact .word
  | fp precision =>
    have eq : (IEEE.Ambient.bits precision x).toNat.toUInt64 = x := by
      rw [←Arithmetic.Ambient.wordBits_nat,Arithmetic.Ambient.word_bits fit]
      simp
    have h : Holds m (box (.fp precision) x) (.word (IEEE.Ambient.bits precision x).toNat.toUInt64) := .fp
    rwa [eq] at h

private theorem identified (h : Holds m v (.word x)) (other : Holds m v raw) : raw = .word x := by
  cases h <;> cases other <;> rfl

private theorem physical {t : Port} {x : UInt64} (fit : x.toNat < 2^t.width)
    (st : Storage n m args c) (hit : args[i]? = some (some (box t x))) : C.Views.readWord c i = some x := by
  obtain ⟨y,read,held⟩ := st.has hit
  rw [identified (boxed fit) held] at read
  simp [C.Views.readWord,read]

private theorem carried {t : Port} {x : UInt64} (fit : x.toNat < 2^t.width) :
    C.Views.convert (storage t == .u32) x = x := by
  cases t with
  | word => rfl
  | fp precision =>
    cases precision
    · change x.toUInt32.toUInt64 = x
      apply UInt64.toNat_inj.mp
      change x.toNat < 2^32 at fit
      simp [UInt64.toNat_toUInt32,Nat.mod_eq_of_lt fit]
    · rfl

theorem supplied (init : Inputs p.records a.proc.decl args) (st : Storage (parameters a.handler).length m args c) :
    Renderer.Floating.Hosted.Ready (route a) args (cells a.handler c) := by
  refine ⟨init,?_⟩
  intro i v place
  change a.handler.params[i]? = some v at place
  have ix := (List.getElem?_eq_some_iff.mp place).1
  rw [count a] at ix
  have slot := getElem?_pos a.proc.decl.args i ix
  obtain ⟨port,pt,role_⟩ := at_slot a slot
  have kind := carrier_at a pt place
  refine ⟨(C.Views.readWord c i).map (fun b => (b.toNat : Int)),by simp [cells,place],?_⟩
  intro x n hit repr_
  have live := init.present i _ slot
  simp [hit] at live
  obtain ⟨v,exists_,shape⟩ := init.stored i _ slot live
  rw [CallInventory.value_eq_join,hit] at exists_
  cases Option.some.inj exists_
  rw [role_.kind] at shape
  obtain ⟨y,fit,rfl⟩ := exists_wire shape
  rw [representation_box fit] at repr_
  cases repr_
  simp [Renderer.Floating.Flow.physical,kind,physical fit st hit]

variable {out : Effect} {ret : C.Scalar.Store}
abbrev Posted := Renderer.Floating.Hosted.Published (route a) args m out ret

theorem received (h : Renderer.Floating.Hosted.Published (route a) args m out ret) :
    Projection.Shared (parameters a.handler).length m out.slots (values a.handler ret) := by
  have sz : out.slots.size = a.handler.params.length := h.size
  refine ⟨by simp [parameters,sz],by simp [parameters,values],?_⟩
  intro i x bound hit
  have ix : i < a.handler.params.length := by simpa [parameters] using bound
  have place := getElem?_pos a.handler.params i ix
  have slot := getElem?_pos a.proc.decl.args i ((count a) ▸ ix)
  obtain ⟨port,pt,role_⟩ := at_slot a slot
  have typed_ := (h.typed _ _ slot).typed x (by rw [CallInventory.value_eq_join,hit]; rfl)
  change Shaped p.records (layout p.records _) x at typed_
  rw [role_.kind] at typed_
  obtain ⟨y,fit,rfl⟩ := exists_wire typed_
  obtain ⟨bits,store_,spec⟩ := h.carries i _ place
  obtain ⟨ty,rfl⟩ := spec _ _ hit (representation_box fit)
  refine ⟨.word y,?_,boxed fit⟩
  simp [values,ix,store_,carrier_at a pt place,Renderer.Floating.Flow.physical,carried fit]

end ViveProofs.Renderer.Views.Ambient
