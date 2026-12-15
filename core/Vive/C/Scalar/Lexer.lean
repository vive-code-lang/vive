-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Names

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

inductive Token where
  | name (s : String)
  | number (n : Nat)
  | unsignedInt (n : Nat)
  | unsigned (n : Nat)
  | symbol (s : String)
  deriving DecidableEq, Repr

abbrev Tokens := List Token

/-- Consume a complete token prefix in one pass, returning the original suffix. -/
def Tokens.dropPrefix? (ts : Tokens) : Tokens → Option Tokens
  | [] => some ts
  | want :: more => match ts with
    | tok :: rest => if tok == want then Tokens.dropPrefix? rest more else none
    | [] => none
termination_by structural wanted => wanted

namespace Lexer

def startsName (c : Char) := c.isAlpha || c == '_'
def continuesName (c : Char) := startsName c || c.isDigit

def spaces (c : Char) := c == ' ' || ('\t' ≤ c && c ≤ '\r')

/-- Extend a decimal prefix. A leading zero cannot have another digit. -/
def takeDigits (numberEnd : Nat → List Char → Option (Token × List Char))
    (n : Nat) : List Char → Option (Token × List Char)
  | [] => numberEnd n []
  | c :: cs =>
    if c.isDigit then
      if n = 0 then none else takeDigits numberEnd (n * 10 + (c.toNat - '0'.toNat)) cs
    else numberEnd n (c :: cs)

/-- Recognize the supported unsigned suffixes and enforce a token boundary. -/
@[inline] def finish (n : Nat) (chars : List Char) : Option (Token × List Char) :=
  let done (t : Token) (rest : List Char) :=
    if !rest.head?.any (fun c => continuesName c || c == '.') then some (t,rest) else none
  match chars with
  | 'U' :: 'L' :: 'L' :: rest | 'U' :: 'L' :: rest => done (.unsigned n) rest
  | 'u' :: rest | 'U' :: rest => done (.unsignedInt n) rest
  | rest => done (.number n) rest

def pairTokens := ["++","+=","&=","^=","--","-=","<<",">>","<=",">=","==","!=","&&","||","->"]

-- Reject longer punctuators and transformations that could otherwise
-- be interpreted as two independently accepted tokens.
def outside := ["*=","/=","%=","|=",
  "<:",":>","<%","%>","%:","/*","//","??",".."]

def singles := "{}[](),.?:;~!+-*/%<>=^|&".toList

def pairStarts : List Char := (outside ++ pairTokens).map String.front

/-- Read a single punctuation token and mark possible compound prefixes. -/
def punctuator (x : Char) : Option (Bool × Token) :=
  if singles.contains x then some (pairStarts.contains x, .symbol (String.singleton x)) else none

/-- Reuse each ASCII punctuation token across workers. -/
private def punctuation := Vector.ofFn (fun i : Fin 128 => punctuator (Char.ofNat i))

private def indexed (x : Char) : Option (Bool × Token) :=
  if h : x.toNat < 128 then punctuation[x.toNat] else punctuator x

@[csimp] private theorem punctuator_eq : punctuator = indexed := by
  funext x
  unfold indexed
  split <;> simp [punctuation]

def symbol (x : Char) (tail : List Char) : Option (Token × List Char) := do
  let (compound,one) ← punctuator x
  let single := (one,tail)
  let y::rest := tail | return single
  -- Every compound's second character also occurs as a compound prefix.
  unless compound && (punctuator y).any (·.1) do return single
  let pair := String.mk [x,y]
  if outside.contains pair then none
  else if pairTokens.contains pair then
    return if (pair == "<<" || pair == ">>") && rest.head? == some '=' then
      (.symbol (pair ++ "="),rest.drop 1) else (.symbol pair,rest)
  else return single

/-- Append the rest of the identifier directly to its result string. -/
def takeName (acc : String) : List Char → String × List Char
  | [] => (acc,[])
  | x :: xs => if continuesName x then takeName (acc.push x) xs else (acc,x :: xs)

/-- Internal scan with source-length fuel and a reverse token accumulator. -/
def scan (fuel : Nat) (chars : List Char) (acc : Tokens)
    (numberEnd : Nat → List Char → Option (Token × List Char) := finish) : Option Tokens :=
  match fuel, chars with
  | _, [] => some acc.reverse
  | 0, _ => none
  | k+1, x::xs => do
    if spaces x then scan k xs acc numberEnd
    else if startsName x then
      let (name,rest) := takeName (String.singleton x) xs
      scan k rest (.name name :: acc) numberEnd
    else if x.isDigit then
      let (t,rest) ← takeDigits numberEnd (x.toNat - '0'.toNat) xs
      scan k rest (t :: acc) numberEnd
    else
      let (t,rest) ← symbol x xs
      scan k rest (t :: acc) numberEnd

def tokenize (source : String) : Option Tokens :=
  scan source.length source.toList []

end Lexer
end Vive.C.Scalar
