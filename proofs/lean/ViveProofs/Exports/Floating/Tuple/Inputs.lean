-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating.Hosted.Tuple
import ViveProofs.Renderer.Floating.Hosted.Optimized
import ViveProofs.ABI.Tuple.Arguments

/-!
# Supplying the inputs of a public word tuple

The raw word associated with each input position has the same value
in the worker frame and its physical C cell. The result positions
start vacant. The proof also transports this input layout through a
reconstructed worker with the same parameter types and modes.
-/

namespace ViveProofs.Exports.Floating.Tuple

open Vive.Core Reference
open Vive.Compiler.ValueABI (WordFrame Words entryArgs)
open Vive.Compiler.RenderedFloating (SameParameters)
open Vive.C.Floating (Worker)
open Renderer.Floating (initial)
open Renderer.Floating.Flow (columns counterpart)
open ABI.Tuple (args_at input_at)

abbrev arguments (n k : Nat) := entryArgs n (n+k)

theorem mode {i : Nat} (f : WordFrame d n k false) (h : d.args[i]? = some v) :
    v.ty = .word ∧ v.live = decide (i < n) ∧ (n ≤ i → d.liveOnExit true v) := by
  obtain ⟨ty,on,ok⟩ := f.2 (v,i) (List.mem_zipIdx_iff_getElem?.mpr h)
  refine ⟨?_,on,fun bound => (ok bound).1⟩
  cases kind : v.ty <;> simp_all

theorem supplied (pin : SameParameters a d) (f : WordFrame d n k false) (words : Words) :
    Renderer.Floating.Flow.Inputs rs a (arguments n k words) := by
  have vals : Typed.Parameters rs a Slot.live (arguments n k words) := by
    intro i v pos
    obtain ⟨x,slot,kind,on⟩ := counterpart pin.symm pos
    obtain ⟨ty,live,_⟩ := mode f slot
    rw [← kind,ty,← on,live]
    have h : i < (arguments n k words).size := by
      simp only [arguments,entryArgs,Array.size_ofFn,← f.1]
      exact (List.getElem?_eq_some_iff.mp slot).1
    rw [getElem!_pos (arguments n k words) i h]
    by_cases input : i < n <;> simp only [arguments,entryArgs,Array.getElem_ofFn,input,decide_true,decide_false,↓reduceIte]
    · exact Typed.Payload.live .word
    · exact Typed.Payload.vacant
  refine ⟨vals.inputs (by simp [arguments,entryArgs,columns pin,f.1]),?_⟩
  intro i v _ pos flag _
  obtain ⟨_,decl,ty,_⟩ := counterpart pin.symm pos
  rw [(mode f decl).1,flag] at ty
  contradiction

theorem same_storage (w : Worker) (nums : Words) (n k : Nat) :
    w.storage (ABI.Tuple.args nums n) = initial w (arguments n k nums) := by
  funext i
  simp only [initial,Vive.C.Scalar.Worker.storage]
  by_cases h : i < n
  · rw [args_at nums i h,input_at (k := k) nums i h]
    rfl
  · have vacant : ((arguments n k nums)[i]?).join = none := by
      by_cases j : i < n+k
      · simp [arguments,entryArgs,h,j]
      · rw [Array.getElem?_eq_none (by simpa [arguments,entryArgs] using Nat.le_of_not_gt j)]
        rfl
    rw [List.getElem?_eq_none (by simpa [ABI.Tuple.args] using Nat.le_of_not_gt h),vacant]
    rfl

end ViveProofs.Exports.Floating.Tuple
