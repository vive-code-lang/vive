-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Half
import ViveProofs.Arithmetic.Ambient.Formula.Frame

/-!
# Ambient half operands and observable results

The wire values preserve each input and output encoding. A valid
cast request refuses exactly when binary16 is unavailable or the
widening word is outside its unsigned 16-bit domain. Refusal
preserves the host state. The raw successful result is observable at
the declared position in the returned Core frame.
-/

namespace ViveProofs.Arithmetic.Ambient.Half

open Vive.IEEE Vive.IEEE.Ambient
open Vive.IEEE.Ambient.Half (Cast Backend)
open Vive.Core.Reference (Effect)
open Vive.Core.Reference.Ambient (inputs)
open Vive.Core.Reference.Ambient.Half (frame)
open Vive.Core.Reference.Ambient.Formula (packed resultSlots)
open ViveProofs.Arithmetic.Ambient.Formula (packed_length packed_unique recover)

variable {op : Cast} {backend : Backend σ} {before after : σ}

theorem input_exact (supplied : Supplied op.inputs [x]) (pass : op.accepts x) :
    (BitVec.ofNat op.src x.toNat).toNat = x.toNat := by
  apply Nat.mod_eq_of_lt
  cases op
  · exact of_decide_eq_true pass
  · exact supplied.1

theorem output_exact (bits : BitVec op.dst) : bits.toNat.toUInt64.toNat = bits.toNat := by
  apply Nat.mod_eq_of_lt
  have n := bits.isLt
  cases op <;> simp only [Cast.dst] at n <;> omega

private theorem output (bits : BitVec op.dst) : Supplied op.outputs [bits.toNat.toUInt64] := by
  have room := bits.isLt
  have eq := output_exact bits
  cases op
  · exact ⟨eq.symm ▸ room,True.intro⟩
  · exact ⟨UInt64.toNat_lt _,True.intro⟩

theorem output_fit (run : op.Exec backend xs before (some ys) after) : Supplied op.outputs ys := by
  have h := run.2
  cases backend
  · cases h.1
  simp only [Cast.effect] at h
  split at h
  · obtain ⟨bits,_,eq⟩ := h
    cases Option.some.inj eq
    exact output bits
  · cases h.1

theorem refusal : op.Exec backend xs before none after ↔
    Supplied op.inputs xs ∧ (backend.isNone ∨ op.accepts (xs.headD 0) = false) ∧ after = before := by
  unfold Cast.Exec
  cases backend <;> cases op.accepts (xs.headD 0) <;> simp [Cast.effect,Vive.IEEE.Ambient.Half.refused]

theorem frame_unique (x : Supplied op.inputs xs) (y : Supplied op.inputs ys)
    (eq : frame op xs none = frame op ys none) : xs = ys := by
  apply packed_unique x y
  have vals := congrArg Array.toList eq
  simp only [frame,List.toList_toArray] at vals
  exact List.append_cancel_right vals

def returned (op : Cast) (out : Effect) :=
  if out.ok then inputs op.outputs (out.slots.toList.drop op.inputs.length ++ [none]) else none

theorem returned_frame (exec : op.Exec backend xs before out after) :
    returned op ⟨out.isSome,frame op xs out,mem⟩ = out := by
  cases out with
  | none => rfl
  | some values =>
    have size := packed_length exec.1
    have fit := output_fit exec
    unfold returned frame
    simp only [Option.isSome_some, ↓reduceIte, List.toList_toArray, resultSlots]
    rw [← size, List.drop_left]
    exact recover fit

end ViveProofs.Arithmetic.Ambient.Half
