-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Operators
import Vive.Compiler.Correspondence.SignedWord.Shift

/-! Check the count and recoverability of a signed left shift.
    Arithmetic right shift is the quotient rounded down. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR
open SignedWord (fits integer)

namespace SignedShifts

private def count? (f : Facts) (c : Term) : Option (Decision f fun v => (c.eval v).toNat < 64) := do
  let d ← f.decide? ⟨.atMost,c,.lit 63⟩
  return d.iff (fun _ => by simp [Test.holds,WordRelation.holds,Term.eval]; omega)

private def recovers? (f : Facts) (x c : Term) :
    Option (Decision f fun v => fits (integer (x.eval v) * 2^((c.eval v).toNat%64))) := do
  let d ← f.decide? ⟨.equal,.binary (.ashr .u64) (.binary .shl x c) c,x⟩
  return d.iff (fun _ => by simp [Test.holds,WordRelation.holds,UInt64.toNat_inj,SignedWord.shl_fits])

def left? (f : Facts) (x c : Term) : Option (Symbolic f fun v => SignedWord.calculate "<<" (x.eval v) (c.eval v)) :=
  guarded (Decision.both (count? f c) (recovers? f x c)) (.binary .shl x c) (fun v => by
    by_cases h : (c.eval v).toNat < 64
    · simp [SignedWord.calculate,h,SignedWord.checked,SignedWord.shl_encode,Nat.mod_eq_of_lt h]
    · simp [SignedWord.calculate,h])

def right? (f : Facts) (x c : Term) : Option (Symbolic f fun v => SignedWord.calculate ">>" (x.eval v) (c.eval v)) :=
  guarded (count? f c) (.binary (.ashr .u64) x c) (fun v => by
    by_cases h : (c.eval v).toNat < 64
    · simp [SignedWord.calculate,h,SignedWord.ashr_value,Nat.mod_eq_of_lt h]
    · simp [SignedWord.calculate,h])

end SignedShifts

end Vive.Compiler.Correspondence.Lexical
