-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Formula.Oracle
import ViveProofs.Arithmetic.Ambient.Formula.Results

/-!
# Recovering a grouped provider's input and result wires

The live argument prefix and the fresh output suffix have the
declared lengths. Applying the wire reader to either populated
segment recovers its exact bit sequence. This makes the values
supplied in a typed source frame unique.
-/

namespace ViveProofs.Arithmetic.Ambient.Formula

open Vive.IEEE.Ambient
open Vive.IEEE.Ambient.Formula (Program)
open Vive.Core.Reference (Effect)
open Vive.Core.Reference.Ambient.Formula (packed frame resultSlots)
open Vive.Core.Reference.Ambient (inputs)

theorem packed_length (h : Supplied ps xs) : (packed ps xs).length = ps.length := by
  simp [packed, supplied_length h]

theorem recover (h : Supplied ps xs) : inputs ps (packed ps xs ++ [none]) = some xs :=
  inputs_iff.mpr ⟨h,rfl⟩

theorem packed_unique (x : Supplied ps xs) (y : Supplied ps ys) (eq : packed ps xs = packed ps ys) : xs = ys := by
  apply Option.some.inj
  rw [← recover x, ← recover y, eq]

theorem frame_unique {p : Program} (x : Supplied p.inputs xs) (y : Supplied p.inputs ys)
    (eq : frame p xs none = frame p ys none) : xs = ys := by
  apply packed_unique x y
  have vals := congrArg Array.toList eq
  simp only [frame,List.toList_toArray] at vals
  exact List.append_cancel_right vals

def returned (p : Program) (out : Effect) :=
  if out.ok then inputs p.outputs (out.slots.toList.drop p.inputs.length ++ [none]) else none

theorem returned_frame (exec : Program.Exec p host xs start out stop) :
    returned p ⟨out.isSome,frame p xs out,mem⟩ = out := by
  cases out with
  | none => rfl
  | some values =>
    have size := packed_length exec.1
    have fit := output_fit exec
    unfold returned frame
    simp only [Option.isSome_some, ↓reduceIte, List.toList_toArray, resultSlots]
    rw [← size, List.drop_left]
    exact recover fit

theorem memory (h : Vive.Core.Reference.Ambient.Formula.oracle host leaf args mem st out after) : out.mem = mem := by
  cases leaf <;> try contradiction
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  rfl

theorem refused (h : Vive.Core.Reference.Ambient.Formula.oracle host leaf args mem st out after) (no : out.ok = false) :
    out.slots = args ∧ after = st := by
  cases leaf <;> try contradiction
  obtain ⟨p,xs,result,_,rfl,exec,rfl⟩ := h
  cases result <;> try contradiction
  exact ⟨rfl,((preflight host p).mp exec.2).2⟩

end ViveProofs.Arithmetic.Ambient.Formula
