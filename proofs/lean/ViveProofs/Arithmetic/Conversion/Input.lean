-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Model
import Vive.Compiler.Correspondence.Conversion.Schema

/-!
# Instantiating a unary numerical conversion

The signature specifies one live input and one vacant output.
Every word or raw floating input of the declared type forms a
valid physical argument tuple. Its symbolic representation at
entry consists of the same bits at input position zero.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open FrameOccupancy.Composition (Inputs Shaped layout)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Floating (word_exact)

def unary (x : Value) : Slots := #[some x, none]

theorem arity (spec : Interface d s) : d.args.length = 2 := by
  have count := congrArg List.length spec
  simpa only [List.length_map, List.length_cons, List.length_nil] using count

private theorem role {i : Nat} (spec : Interface d s) (hit : d.args[i]? = some a) :
    (i = 0 ∧ a.ty = s.input ∧ a.live = true) ∨ (i = 1 ∧ a.ty = s.output ∧ a.live = false) := by
  have info := congrArg (fun ps : List (Ty × Bool) => ps[i]?) spec
  simp only [List.getElem?_map, hit, Option.map_some] at info
  match i with
  | 0 => exact .inl ⟨rfl, Prod.mk.inj (Option.some.inj info)⟩
  | 1 => exact .inr ⟨rfl, Prod.mk.inj (Option.some.inj info)⟩
  | _+2 => simp at info

theorem supply (spec : Interface d s) (numeric : s.input.isByteView = false)
    (source : Shaped rs (layout rs s.input) value) : Inputs rs d (unary value) := by
  refine ⟨(arity spec).symm, ?_, ?_, ?_⟩
  · intro i a hit
    rcases role spec hit with ⟨rfl, _, live⟩ | ⟨rfl, _, live⟩ <;> rw [live] <;> rfl
  · intro i a hit present view
    rcases role spec hit with ⟨_, ty, _⟩ | ⟨_, _, live⟩
    · rw [ty, numeric] at view
      contradiction
    · rw [live] at present
      contradiction
  · intro i a hit present
    rcases role spec hit with ⟨rfl, ty, _⟩ | ⟨_, _, live⟩
    · exact ⟨value, rfl, ty ▸ source⟩
    · rw [live] at present
      contradiction

theorem unary_word (w : UInt64) : inputs (unary (.word w)) 0 = w := rfl
theorem unary_float (p : Precision) (bits : Raw p) : inputs (unary (.fp p bits)) 0 = bits.toNat.toUInt64 := rfl

end ViveProofs.Arithmetic.Conversion
