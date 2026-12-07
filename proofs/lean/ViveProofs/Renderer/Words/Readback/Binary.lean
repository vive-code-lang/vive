-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Readback.Calls
import ViveProofs.Renderer.Operands.Composites

/-! Expressions for shifts, products, packed operations and scalar
    arithmetic in the C word renderer. -/
namespace ViveProofs.Renderer.Words.Readback
open Vive.C.Scalar (CType Expr)
open Vive.Core.Native.ScalarC.Workers (masked wordBinary)
open Operands (Simple Phrase)
open Vive.Core.IR (WordWidth Bin)
open Vive.C.Scalar.SignedShift (unsigned)
variable {scope : Vive.C.Scalar.Parser.Scope}

private theorem rendered (x : String) : toString x = x := rfl

private theorem convert (w : WordWidth) (a : Simple src x scope) :
    Simple ("(uint" ++ toString w.bits ++ "_t)" ++ src) (.cast (unsigned w) x) scope := by
  have lex : Lexer.Lexed ("uint" ++ toString w.bits ++ "_t") [.name ("uint" ++ toString w.bits ++ "_t")] := by
    cases w <;> exact Lexer.tokenize_iff.mp rfl
  have type_ : CType.parse? ("uint" ++ toString w.bits ++ "_t") = some (unsigned w) := by cases w <;> rfl
  simpa only [String.append_assoc] using a.convert lex type_

private theorem packed (a : Simple left x scope) (b : Simple right y scope) (p : Prefix n) :
    Simple (Vive.C.binary (.lanes op w) left right n) (wordBinary (.lanes op w) x y) scope := by
  have h := call (p.lane op w) (lane_dispatch op w n) a b
  simpa only [Vive.C.binary,wordBinary,Vive.C.Scalar.WordHelper.Kind.call,rendered,
    String.empty_append,String.append_empty] using h

private theorem shift (a : Simple left x scope) (b : Simple right y scope) (p : Prefix n) :
    Simple (Vive.C.binary (.ashr w) left right n) (wordBinary (.ashr w) x y) scope := by
  have h := call (p.shift w) (shift_dispatch w n) (convert w a.group) b
  have r := convert .u64 h
  simp only [Vive.C.binary,wordBinary,rendered,String.empty_append,String.append_empty,
    String.append_assoc] at r ⊢
  exact r

private theorem distance (b : Simple right y scope) : Simple ("(" ++ right ++ " & 63)") (masked y) scope := by
  have n : Simple "63" (.literal .int 63) scope := Simple.number (n := 63) (by decide)
  have m := (b.binary n "&" 6 (.binary .band)).group (by decide)
  simp only [String.append_assoc] at m ⊢
  exact m

private theorem order (a : Simple left x scope) (b : Simple right y scope) :
    Phrase 10 (Vive.C.binary .order left right n) (wordBinary .order x y) scope := by
  have zero : Simple "0" (.literal .int 0) scope := Simple.number (n := 0) (by decide)
  have one : Simple "1" (.literal .int 1) scope := Simple.number (n := 1) (by decide)
  have two : Simple "2" (.literal .int 2) scope := Simple.number (n := 2) (by decide)
  have eq := a.binary b "==" 7 (.binary .eq)
  have lt := a.binary b "<" 8 (.binary .lt)
  have side := lt.ternary (zero.power 1) (two.power 1) (by decide) (by decide) (by decide)
  have term := eq.ternary (one.power 1) (side.power 1) (by decide) (by decide) (by decide)
  have result := term.power 10
  simp only [Vive.C.binary,rendered,String.append_assoc] at result ⊢
  exact result

def precedence : Bin → Nat
  | .bor => 4 | .xor => 5 | .band => 6
  | .shl | .shr => 9
  | .add | .sub | .order => 10
  | .mul => 11
  | .ashr .. | .lanes .. | .mulHi => 12

theorem positive (op : Bin) : 1 ≤ precedence op := by cases op <;> simp [precedence]

theorem binary (a : Simple left x scope) (b : Simple right y scope) (p : Prefix n) (op : Bin) :
    Phrase (precedence op) (Vive.C.binary op left right n) (wordBinary op x y) scope := by
  cases op
  case lanes fn w => exact (packed a b p).power 12
  case ashr w => exact (shift a b p).power 12
  case order => exact order a b
  case mulHi => exact (mulHi a b).power 12
  all_goals simp only [Vive.C.binary,rendered,String.empty_append,String.append_empty,
    wordBinary,precedence,String.append_assoc]
  case shl =>
    have h := a.binary (distance b) "<<" 9 (.binary .shl)
    simp only [String.append_assoc] at h
    exact h
  case shr =>
    have h := a.binary (distance b) ">>" 9 (.binary .shr)
    simp only [String.append_assoc] at h
    exact h
  case add => simpa only [String.append_assoc] using a.binary b "+" 10 (.binary .add)
  case sub => simpa only [String.append_assoc] using a.binary b "-" 10 (.binary .sub)
  case mul => simpa only [String.append_assoc] using a.binary b "*" 11 (.binary .mul)
  case band => simpa only [String.append_assoc] using a.binary b "&" 6 (.binary .band)
  case bor => simpa only [String.append_assoc] using a.binary b "|" 4 (.binary .bor)
  case xor => simpa only [String.append_assoc] using a.binary b "^" 5 (.binary .xor)

end ViveProofs.Renderer.Words.Readback
