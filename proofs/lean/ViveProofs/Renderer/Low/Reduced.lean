-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Low.Reduced
import ViveProofs.Renderer.Words.Narrow

/-! An unsigned 32-bit expression computes the projection of the
    corresponding full word. When the result fits it is exact. -/
namespace ViveProofs.Renderer.Low
open Vive.Core Reference Native
open Vive.C.Scalar
open ScalarC.Low (reducedAt)
open ScalarC.Workers (Formula)
variable {f : Formula} {s : Slots} {v : UInt64}

theorem reduced_eval {get : Lookup} (operands : Words.Narrow.Operands homes get s f)
    (term : reducedAt homes f = some e) (got : Words.value s f = .ok v) :
    ∃ t, Eval get e t v.toUInt32.toNat := by
  cases f with
  | word a =>
    cases a with
    | reg => contradiction
    | lit k =>
      cases got
      cases Option.some.inj term
      exact ⟨.u64,eval_literal (by simpa using word_range v.toUInt32.toUInt64)⟩
  | binary op x y =>
    by_cases mod : LowWord.modular op = true
    · simp only [reducedAt,mod,guard,if_true] at term
      obtain ⟨_,_,term⟩ := Option.bind_eq_some.mp term
      obtain ⟨_,hx,rest⟩ := Option.bind_eq_some.mp term
      obtain ⟨_,hy,expr⟩ := Option.bind_eq_some.mp rest
      obtain ⟨_,left,got⟩ := Result.bind_ok got
      obtain ⟨_,right,eq⟩ := Result.bind_ok got
      cases eq
      obtain ⟨_,a⟩ := operands x (.head _) hx left
      obtain ⟨_,b⟩ := operands y (.tail _ (.head _)) hy right
      cases Option.some.inj expr
      exact ⟨.u32,Words.LowBits.modular (Words.LowBits.cast a) (Words.LowBits.cast b) mod⟩
    · simp only [reducedAt,guard,if_neg mod] at term
      contradiction
  | zeros | select => contradiction

theorem reduced_exact {get : Lookup} (operands : Words.Narrow.Operands homes get s f)
    (term : reducedAt homes f = some e) (got : Words.value s f = .ok v) (fit : v.toNat < 2^32) :
    ∃ t, Eval get e t v.toNat := by
  simpa [UInt64.toNat_toUInt32,Nat.mod_eq_of_lt fit] using reduced_eval operands term got

end ViveProofs.Renderer.Low
