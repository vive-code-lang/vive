-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ambient.Frame
import ViveProofs.Renderer.Views.Group.States

/-! A numeric handler returns a typed row, retaining live inputs
    and initializing the selected output stages. Its numerical
    objects carry neither local loans nor mutable byte ranges. -/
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

variable {a : Leaf p u.definitions name sym} {out : Effect} {ret : C.Scalar.Store}

theorem committed (h : Renderer.Floating.Hosted.Published (route a) args m out ret) :
    out.slots = Provider.commit a.proc.decl args out.slots out.ok := by
  have size_ : out.slots.size = a.proc.decl.args.length := h.size.trans (count a)
  apply Array.ext
  · simp [Provider.commit,size_]
  · intro i left right
    have pos := getElem?_pos a.proc.decl.args i (size_ ▸ left)
    rw [←getElem!_pos out.slots i left,←getElem!_pos (Provider.commit a.proc.decl args out.slots out.ok) i right,Provider.commit_at pos]
    split
    · split
      · have eq := h.preserved i _ pos (by assumption) (by assumption)
        simpa only [CallInventory.value_eq_join] using congrArg Option.join eq
      · rfl
    · have off : out.slots[i]!.isSome = a.proc.decl.liveOnExit out.ok a.proc.decl.args[i] := (h.typed i _ pos).present
      cases hit : out.slots[i]! <;> simp_all

open C.Floating.Ambient (Handler)
variable {handler : Handler}

theorem normalized : C.Views.Normalized (parameters handler) (values handler ret) := by
  intro i x hit low
  have j : i < handler.params.length := by simpa [values] using (Array.getElem?_eq_some_iff.mp hit).1
  have is32 : handler.params[i].ty = .u32 := by
    simpa [C.Views.word32,parameters,C.Views.Ambient.variable_,j] using low
  simp only [values,Array.getElem?_ofFn,dif_pos j,Option.some.injEq] at hit
  obtain ⟨_,_,eq⟩ := Option.map_eq_some'.mp hit
  cases eq
  simp [is32,C.Views.convert,UInt32.toNat_toUInt64]
  omega

theorem no_loan (i k : Nat) (v : UInt64) (fit : i < handler.params.length) :
    (values handler ret)[i]! ≠ some (.loan (some k) v) := by
  intro bad
  have j : i < (values handler ret).size := by simpa [values] using fit
  rw [getElem!_pos (values handler ret) i j] at bad
  simp only [values,Array.getElem_ofFn] at bad
  obtain ⟨_,_,bad⟩ := Option.map_eq_some'.mp bad
  cases bad

theorem footprint_empty : Group.Within (footprint (parameters handler) c) area := by
  rintro _ _ ⟨i,_,edit,_⟩
  simp [parameters,C.Views.Ambient.variable_] at edit

end ViveProofs.Renderer.Views.Ambient
