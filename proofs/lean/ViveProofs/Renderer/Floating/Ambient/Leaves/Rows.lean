-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Leaves.Roles

/-!
# Logical rows of inputs and staged results

The complete returned frame concatenates the original live inputs
with either the typed result row or a row of vacancies. Positional
lemmas identify each populated value and the exact size of the
frame. The physical overlay writes only the populated suffix.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Leaves

open Vive.IEEE.Ambient (Supplied Port)
open Vive.Core.Reference (Slots Value)
open Vive.Core.Reference.Ambient (box)
open Vive.Core.Reference.Ambient.Formula (packed resultSlots)
open Vive.C.Floating.Ambient (Handler)
open Vive.C.Scalar (Store)
open Arithmetic.Ambient.Formula (packed_length)
open Arithmetic.Ambient (supplied_length)

theorem packed_at {i : Nat} (pp : ps[i]? = some p) (yy : ys[i]? = some y) :
    (packed ps ys)[i]? = some (some (box p y)) := by
  simp [packed,List.getElem?_map,List.getElem?_zipWith,pp,yy]

theorem supply_at {i : Nat} (ok : Supplied ps xs) (port : ps[i]? = some p) :
    ∃ x, xs[i]? = some x ∧ x.toNat < 2^p.width := by
  induction ps generalizing i xs with
  | nil => simp at port
  | cons k ks ih =>
    cases xs with
    | nil => contradiction
    | cons w ws =>
      cases i with
      | zero => cases Option.some.inj port; exact ⟨w,rfl,ok.1⟩
      | succ i => exact ih (xs := ws) (i := i) ok.2 port

abbrev packet (ins outs : List Port) (xs : List UInt64) (res : Option (List UInt64)) : Slots :=
  (packed ins xs ++ resultSlots outs res).toArray

abbrev slots (h : Handler) := packet h.inputs h.outputs

def installed (h : Handler) (store : Store) : Option (List UInt64) → Store
  | none => store
  | some out => Formula.install store h.inputs.length h.outputs out

def Fit (outs : List Port) (ws : Option (List UInt64)) := ∀ vs, ws = some vs → Supplied outs vs

abbrev Fitted (h : Handler) := Fit h.outputs

variable {h : Handler} {ins outs : List Port}

theorem frame_size (xsFit : Supplied ins xs) (wsFit : Fit outs ws) :
    (packet ins outs xs ws).size = (ins++outs).length := by
  have len : (resultSlots outs ws).length = outs.length := by
    cases ws with
    | none => simp [resultSlots]
    | some vals => exact packed_length (wsFit vals rfl)
  simp [packet,packed_length xsFit,len]

theorem input_at {i : Nat} (valid : Supplied ins xs) (port : ins[i]? = some p) (word : xs[i]? = some x) :
    (packet ins outs xs res)[i]? = some (some (box p x)) := by
  have inside : i < (packed ins xs).length := by
    rw [packed_length valid]
    exact (List.getElem?_eq_some_iff.mp port).1
  simp only [packet,List.getElem?_toArray, List.getElem?_append_left inside,packed_at port word]

theorem result_at (valid : Supplied ins xs) (k : Nat) :
    (packet ins outs xs res)[ins.length+k]? = (resultSlots outs res)[k]? := by
  have hi := packed_length valid
  simp only [packet,List.getElem?_toArray]
  rw [List.getElem?_append_right (show (packed ins xs).length ≤ ins.length+k by omega),hi,Nat.add_sub_cancel_left]

theorem vacant_at (valid : Supplied ins xs) (inside : k < outs.length) :
    (packet ins outs xs none)[ins.length+k]? = some none := by simp [result_at valid,resultSlots,inside]

theorem filled_at {k : Nat} (valid : Supplied ins xs) (port : outs[k]? = some p) (word : ws[k]? = some w) :
    (packet ins outs xs (some ws))[ins.length+k]? = some (some (box p w)) :=
  (result_at valid k).trans (packed_at port word)

theorem retained (valid : Supplied ins xs) (idx : j < ins.length) :
    (packet ins outs xs res)[j]? = (packet ins outs xs none)[j]? := by
  have hi := getElem?_pos ins j idx
  obtain ⟨_,word,_⟩ := supply_at valid hi
  exact (input_at valid hi word).trans (input_at (res := none) valid hi word).symm

theorem slots_size (xsFit : Supplied h.inputs xs) (wsFit : Fitted h ws) :
    (slots h xs ws).size = (ports h).length := frame_size xsFit wsFit

theorem installed_outside (other : j < h.inputs.length ∨ h.inputs.length + h.outputs.length ≤ j) :
    installed h store w j = store j := by cases w <;> first | rfl | exact Formula.install_other other

theorem installed_result {k : Nat} (port : h.outputs[k]? = some p) (word : ws[k]? = some w) :
    installed h store (some ws) (h.inputs.length+k) = some (Vive.C.Floating.Ambient.object p w) :=
  Formula.install_at port word

end ViveProofs.Renderer.Floating.Ambient.Leaves
