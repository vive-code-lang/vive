-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values

/-!
# Tokens of the emitted scalar C fragment

Only ASCII names, decimal integer tokens, punctuation and whitespace
are in this fragment. Numeric tokens with a leading zero must be zero
itself. The parser recognizes the standard exact-width constant macros
before preprocessing. It assumes the standard typedefs and macro
definitions, without local redefinitions. Directives and comments
require a preprocessor and fall outside these blocks.
-/

namespace Vive.C.Scalar

def CType.parse? : String → Option CType
  | "_Bool" | "bool" => some .boolean
  | "int" => some .int
  | "unsigned" => some (.fixed ⟨false,.u32⟩)
  | "int8_t" => some (.fixed ⟨true,.u8⟩)
  | "uint8_t" => some (.fixed ⟨false,.u8⟩)
  | "int16_t" => some (.fixed ⟨true,.u16⟩)
  | "uint16_t" => some (.fixed ⟨false,.u16⟩)
  | "int32_t" => some .int
  | "uint32_t" => some (.fixed ⟨false,.u32⟩)
  | "int64_t" => some .i64
  | "uint64_t" => some .u64
  | "__int128" => some .wide
  | "__uint128_t" => some .uwide
  | _ => none

inductive Token where
  | name (s : String)
  | number (n : Nat)
  | unsignedInt (n : Nat)
  | unsigned (n : Nat)
  | symbol (s : String)
  deriving DecidableEq, Repr

abbrev Tokens := List Token

namespace Lexer

def startsName (c : Char) := c.isAlpha || c == '_'
def continuesName (c : Char) := startsName c || c.isDigit

def spaces (c : Char) := c == ' ' || ('\t' ≤ c && c ≤ '\r')

def reserved : List String := [
  "auto","break","case","char","const","continue","default","do","double","else","enum","extern",
  "float","for","goto","if","inline","int","long","register","restrict","return","short","signed",
  "sizeof","static","struct","switch","typedef","union","unsigned","void","volatile","while",
  "_Alignas","_Alignof","_Atomic","_Bool","_Complex","_Generic","_Imaginary","_Noreturn",
  "_Static_assert","_Thread_local","bool","true","false","NULL","INT64_C","UINT64_C","UINT32_C","UINT8_MAX","UINT16_MAX","VV_RESTRICT",
  "CHAR_BIT","vv_select","vv_select32","vv_word_min","vv_word_max","vv_clz64","vv_ctz64","vv_clz64_from32","vv_ctz64_from32"]

/-- Name tokens include C keywords. Only unreserved names name objects. -/
def identifier (s : String) : Bool :=
  (CType.parse? s).isNone && !reserved.contains s && !s.startsWith "__"

def decimal (chars : List Char) : Option Nat :=
  match chars with
  | '0' :: _ :: _ => none
  | _ => (String.mk chars).toNat?

/-- Recognize the supported unsigned suffixes and enforce a token boundary. -/
@[inline] def finish (n : Nat) (chars : List Char) : Option (Token × List Char) :=
  let done (t : Token) (rest : List Char) :=
    if !rest.head?.any (fun c => continuesName c || c == '.') then some (t,rest) else none
  match chars with
  | 'U' :: 'L' :: 'L' :: rest | 'U' :: 'L' :: rest => done (.unsigned n) rest
  | 'u' :: rest | 'U' :: rest => done (.unsignedInt n) rest
  | rest => done (.number n) rest

def pairTokens := ["++","+=","&=","--","-=","<<",">>","<=",">=","==","!=","&&","||","->"]

-- Reject longer punctuators and transformations that could otherwise
-- be interpreted as two independently accepted tokens.
def outside := ["*=","/=","%=","^=","|=",
  "<:",":>","<%","%>","%:","/*","//","??",".."]

def singles := "{}[](),.?:;~!+-*/%<>=^|&".toList

def symbol (x : Char) (tail : List Char) : Option (Token × List Char) := do
  if let y::rest := tail then
    let pair := String.mk [x,y]
    if outside.contains pair then none
    if pairTokens.contains pair then
      if (pair == "<<" || pair == ">>") then
        if let '=' :: more := rest then return (.symbol (pair ++ "="),more)
      return (.symbol pair,rest)
  guard (singles.contains x)
  return (.symbol (String.singleton x),tail)

/-- Internal scan with source-length fuel and a reverse token accumulator. -/
def scan (fuel : Nat) (chars : List Char) (acc : Tokens)
    (numberEnd : Nat → List Char → Option (Token × List Char) := finish) : Option Tokens :=
  match fuel, chars with
  | _, [] => some acc.reverse
  | 0, _ => none
  | k+1, x::xs => do
    if spaces x then scan k xs acc numberEnd
    else if startsName x then
      let name := String.mk (x :: xs.takeWhile continuesName)
      scan k (xs.dropWhile continuesName) (.name name :: acc) numberEnd
    else if x.isDigit then
      let n ← decimal (x :: xs.takeWhile Char.isDigit)
      let (t,rest) ← numberEnd n (xs.dropWhile Char.isDigit)
      scan k rest (t :: acc) numberEnd
    else
      let (t,rest) ← symbol x xs
      scan k rest (t :: acc) numberEnd

def tokenize (source : String) : Option Tokens :=
  scan source.length source.toList []

end Lexer
end Vive.C.Scalar
