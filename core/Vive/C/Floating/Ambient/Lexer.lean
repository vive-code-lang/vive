-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Hexadecimal
import Vive.C.Scalar.Function

/-!
# Lexing hexadecimal constants in ambient C workers

The common scalar lexer consumes every segment between hexadecimal
literals. A hexadecimal token begins at a token boundary. Its
nonempty coefficient is a sequence of nibbles. Integer constants
enter the integer token stream. A floating token includes a binary
exponent and optional single-precision suffix. Its entire spelling
is retained for the exact floating literal reader.
-/

namespace Vive.C.Floating.Ambient

open Scalar (Token Tokens)
namespace Lexer

private def mark (c : Char) := Scalar.Lexer.continuesName c || c == '.'
private def digit (c : Char) := (Core.ByteLiterals.hex c).isSome

private def floating (num rest : List Char) : Option (Token × List Char) := do
  let (sign,cs) := match rest with
    | '-'::cs => (['-'],cs)
    | _ => ([],rest)
  let exp := cs.takeWhile Char.isDigit
  guard (!exp.isEmpty)
  let ending := cs.dropWhile Char.isDigit
  let (suffix,tail) := match ending with
    | 'f'::tail => (['f'],tail)
    | _ => ([],ending)
  guard (!tail.head?.any mark)
  return (.symbol (String.mk (['0','x'] ++ num ++ ['p'] ++ sign ++ exp ++ suffix)),tail)

private def number (cs : List Char) : Option (Token × List Char) := do
  let digits := cs.takeWhile digit
  guard (!digits.isEmpty)
  let rest := cs.dropWhile digit
  if let 'p'::tail := rest then return ← floating digits tail
  guard (!rest.head?.any mark)
  return (.number (← Hexadecimal.digits? digits 0),rest)

private def segment (rev : List Char) := Scalar.Lexer.tokenize (String.mk rev.reverse)

private def pieces : Nat → List Char → List Char → Tokens → Option Tokens
  | _, [], cs, acc => do return acc.reverse ++ (← segment cs)
  | 0, _, _, _ => none
  | fuel+1, '0'::'x'::xs, cs, acc => do
    guard (!cs.head?.any mark)
    let tok ← segment cs
    let (n,tail) ← number xs
    pieces fuel tail [] (n :: tok.reverse ++ acc)
  | fuel+1, c::xs, cs, acc => pieces fuel xs (c::cs) acc

def tokenize (text : String) : Option Tokens := do
  let src ← Scalar.Lexer.functionSource text
  if (src.splitOn "0x").length > 1 then pieces src.length src.toList [] [] else Scalar.Lexer.tokenize src

end Lexer

end Vive.C.Floating.Ambient
