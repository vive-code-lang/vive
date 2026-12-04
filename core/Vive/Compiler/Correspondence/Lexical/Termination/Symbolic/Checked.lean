-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Binary

/-! A checked source operation retains its word formula whenever it
    succeeds. A refusal ends the current value computation. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
open Core.IR (Bin)

private theorem unsigned {k : Arithmetic} (calc_ : Correspondence.Word.arithmetic k false x y = some z) :
    k.op.eval x y = z := by
  by_cases h : k.fits x y
  · have value := Arithmetic.exact_result h
    simpa [Correspondence.Word.arithmetic,h,←value] using calc_
  · simp [Correspondence.Word.arithmetic,h] at calc_

private theorem shifted (calc_ : Correspondence.Word.shiftRight false x y = some z) : Bin.shr.eval x y = z := by
  by_cases h : y.toNat < 64
  · have value := (Arithmetic.shifts x y).1
    rw [Nat.mod_eq_of_lt h] at value
    simpa [Correspondence.Word.shiftRight,h,←value] using calc_
  · simp [Correspondence.Word.shiftRight,h] at calc_

private def raw (op : Bin) (correct : ∀ {x y z}, f x y = some z → op.eval x y = z) : Operator f :=
  ⟨Term.binary op,fun h => (Term.eval_binary ..).trans (correct h)⟩

private def operator? : (token : String) → Option (Operator (operation false token))
  | "+" => some (raw .add (fun h => unsigned (k := .add) h))
  | "-" => some (raw .sub (fun h => unsigned (k := .sub) h))
  | ">>" => some (raw .shr shifted)
  | _ => none

def checked (op : String) (x : Summary env a) (y : Summary env b) : Summary env (.binary op a b) :=
  match operator? op with
  | some f => binary x y f (fun run => arithmetic run)
  | none => .unknown

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
