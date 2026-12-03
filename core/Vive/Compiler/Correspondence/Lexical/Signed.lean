-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SignedArithmetic
import Vive.Compiler.Correspondence.Lexical.SignedShifts

/-! Select a proof for the numeric interpretation at an authored
    operator. Equality compares the original words, and order
    comparisons use their biased representation. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR

private def signed? (f : Facts) (op : String) (x y : Term) :
    Option (Symbolic f fun v => SignedWord.calculate op (x.eval v) (y.eval v)) :=
  match op with
  | "+" => SignedArithmetic.check? f .add x y
  | "-" => SignedArithmetic.check? f .sub x y
  | "*" => SignedArithmetic.check? f .mul x y
  | "/" => SignedDivision.quotient? f x y
  | "%" => SignedDivision.remainder? f x y
  | "<<" => SignedShifts.left? f x y
  | ">>" => SignedShifts.right? f x y
  | "&" => operator? f "&" x y
  | "|" => operator? f "|" x y
  | "^" => operator? f "^" x y
  | _ => none

def operation? (f : Facts) (signed : Bool) (op : String) (x y : Term) :
    Option (Symbolic f fun v => operation signed op (x.eval v) (y.eval v)) :=
  match signed with
  | false => operator? f op x y
  | true => signed? f op x y

def Term.operand (signed : Bool) (r : WordRelation) (x : Term) :=
  if signed then match r with | .equal | .different => x | _ => x.bias
  else x

private theorem operand_true : (Term.operand true r x).eval v = SignedWord.operand r (x.eval v) := by
  cases r <;> simp [Term.operand,SignedWord.operand]

def Test.ofRelation (signed : Bool) (r : WordRelation) (x y : Term) :=
  Test.mk r (.operand signed r x) (.operand signed r y)

theorem Test.compares (x y : Term) :
    comparison signed r (x.eval v) (y.eval v) = if (ofRelation signed r x y).holds v then 1 else 0 := by
  cases signed with
  | false => simp [comparison,boolWord,ofRelation,Term.operand,Test.holds]
  | true => simp [comparison,boolWord,ofRelation,Test.holds,operand_true,SignedWord.relation]

end Vive.Compiler.Correspondence.Lexical
