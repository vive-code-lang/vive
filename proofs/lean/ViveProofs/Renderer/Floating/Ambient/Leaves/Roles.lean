-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Leaves.Execution
import ViveProofs.Renderer.Floating.Group.Routes

/-!
# Positional types and exit roles at a parsed numeric boundary

The declaration and C prototype have the same ordered sequence
of incoming and result carriers. Each incoming position remains
occupied on success and refusal. Each result is vacant on entry
and refusal, and occupied on success. Typed values inhabit these
positions exactly when they are the boxed representation of a
wire value of the required width.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Leaves

open Vive.IEEE.Ambient
open Vive.Core (Ty Proc Slot)
open Vive.Core.Reference (Slots Value)
open Vive.Core.Reference.FrameOccupancy.Composition (Shaped layout Inputs)
open Vive.Core.Reference.Ambient (typeOf box unbox)
open Vive.Core.Native.FloatingC.Ambient (Leaf FrameShape modes)
open Vive.C.Floating.Ambient (Handler storage)
open Arithmetic.Ambient (wordBits_nat bits_word)

abbrev ports (h : Handler) := h.inputs ++ h.outputs

def role (p : Port) (live : Bool) := (typeOf p,live,true,live)

variable (c : Leaf p ts name sym)

theorem frame_length (shape : FrameShape d ins outs) : d.args.length = (ins++outs).length := by
  simpa using congrArg List.length shape.2

theorem length : c.proc.decl.args.length = (ports c.handler).length := frame_length c.shape

theorem carriers : c.handler.params.map Vive.C.Scalar.Variable.ty = (ports c.handler).map storage := by
  cases c with
  | single a =>
    obtain ⟨_,_,parsed,_⟩ := a.definition
    exact (Vive.C.Floating.Ambient.signature_of_read parsed).1
  | cast _ _ a =>
    obtain ⟨_,_,parsed,_⟩ := a.definition
    exact Vive.C.Floating.Ambient.Half.signature_of_read parsed
  | formulas _ a =>
    obtain ⟨_,_,parsed,_⟩ := a.definition
    exact (Vive.C.Floating.Ambient.Formula.signature_of_read parsed).1

theorem count : c.handler.params.length = c.proc.decl.args.length := by
  rw [length]
  simpa using congrArg List.length (carriers c)

private theorem role_at {ins outs : List Port} {i : Nat} (hit : (ins++outs)[i]? = some port) :
    ((ins.map (role · true)) ++ outs.map (role · false))[i]? = some (role port (i < ins.length)) := by
  by_cases lt : i < ins.length
  · rw [List.getElem?_append_left lt] at hit
    rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map,hit]
    simp [lt]
  · rw [List.getElem?_append_right (by omega)] at hit
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt lt),List.length_map,List.getElem?_map,hit]
    simp [lt]

structure Role (d : Proc) (i : Nat) (port : Port) (live : Bool) (slot : Slot) : Prop where
  declared : d.args[i]? = some slot
  kind : slot.ty = typeOf port
  entry : slot.live = live
  success : d.liveOnExit true slot = true
  refusal : d.liveOnExit false slot = live

theorem frame_port (shape : FrameShape d ins outs) {i : Nat} (hit : (ins ++ outs)[i]? = some port) :
    ∃ slot, Role d i port (i < ins.length) slot := by
  have eq := congrArg (fun xs : List (Ty × Bool × Bool × Bool) => xs[i]?) shape.2
  dsimp only at eq
  have role_ := role_at hit
  have selected : (d.args[i]?).map (modes d) =
      some (role port (i < ins.length)) := by
    rw [← List.getElem?_map, eq]; exact role_
  obtain ⟨a,h,props⟩ := Option.map_eq_some'.mp selected
  simp only [modes,role,Prod.mk.injEq] at props
  exact ⟨a,h,props.1,props.2.1,props.2.2.1,props.2.2.2⟩

theorem frame_slot (shape : FrameShape d ins outs) {i : Nat} (slot : d.args[i]? = some a) :
    ∃ port, (ins ++ outs)[i]? = some port ∧ Role d i port (i < ins.length) a := by
  have lt := (List.getElem?_eq_some_iff.mp slot).1
  rw [frame_length shape] at lt
  have hit := getElem?_pos (ins ++ outs) i lt
  obtain ⟨_,match_⟩ := frame_port shape hit
  cases Option.some.inj (match_.declared.symm.trans slot)
  exact ⟨_,hit,match_⟩

theorem at_port {i : Nat} (hit : (ports c.handler)[i]? = some port) :
    ∃ slot, Role c.proc.decl i port (i < c.handler.inputs.length) slot := frame_port c.shape hit

theorem at_slot {i : Nat} (slot : c.proc.decl.args[i]? = some a) :
    ∃ port, (ports c.handler)[i]? = some port ∧ Role c.proc.decl i port (i < c.handler.inputs.length) a :=
  frame_slot c.shape slot

theorem carrier_at {i : Nat} (pp : (ports c.handler)[i]? = some port) (v : c.handler.params[i]? = some var) :
    var.ty = storage port := by
  have eq := congrArg (fun xs : List Vive.C.Scalar.CType => xs[i]?) (carriers c)
  simp only [List.getElem?_map,pp,v] at eq
  exact Option.some.inj eq

theorem boxed [Vive.Core.Reference.Resources] (p : Port) (w : UInt64) : Shaped rs (layout rs (typeOf p)) (box p w) := by
  cases p <;> constructor

theorem exists_wire [Vive.Core.Reference.Resources] {p : Port} (h : Shaped rs (layout rs (typeOf p)) v) :
    ∃ w, w.toNat < 2^p.width ∧ v = box p w := by
  cases p <;> cases h
  case word.word x => exact ⟨x,x.toNat_lt,rfl⟩
  case fp.fp p x => exact ⟨wordBits x,by rw [wordBits_nat]; exact x.isLt,by simp [box,bits_word]⟩

theorem representation_box {p : Port} {w : UInt64} (fit : w.toNat < 2^p.width) :
    representation (box p w) = some ⟨storage p, w.toNat⟩ := by
  cases p with
  | word => rfl
  | fp q =>
    have eq := Arithmetic.Ambient.word_bits (p := q) fit
    have same : (bits q w).toNat = w.toNat := by rw [← wordBits_nat,eq]
    simp [box,representation,same,storage]

end ViveProofs.Renderer.Floating.Ambient.Leaves
