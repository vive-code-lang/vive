-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Adapter
import Vive.C.Floating.Parser
import Vive.C.Floating.Ambient.Lexer

/-!
# Reading ambient C argument and guard syntax

The bounded C grammar distinguishes input pointer dereferences, value
parameters, write-through destinations, floating bitcasts, and casts
through each integer width. The shifted signed input check includes
the full unsigned constant macro. Every occurrence of a guard's input
must name the same incoming slot.
-/

namespace Vive.C.Floating.Ambient

open Scalar (Tokens Token Variable)
open IEEE IEEE.Ambient
namespace Reader

abbrev Read := StateT Tokens Option

def next : Read Token
  | [] => none
  | t :: ts => some (t,ts)

def keyword (s : String) : Read Unit := do guard ((← next) = .name s)
def punct (s : String) : Read Unit := do guard ((← next) = .symbol s)

def name : Read String := do
  let .name s ← next | failure
  return s

def symbol : Read String := do
  let .symbol s ← next | failure
  return s

def named (f : String → Option α) : Read α := do
  let some x := f (← name) | failure
  return x

def op (f : String → Option α) : Read α := do
  let some x := f (← symbol) | failure
  return x

def paren (read : Read α) : Read α := do
  punct "("
  let a ← read
  punct ")"
  return a

def number : Read Nat := do
  let .number n ← next | failure
  return n

def u64 : Read Nat := do
  keyword "UINT64_C"
  let n ← paren number
  guard (n < 2^64)
  return n

def cast (typeName : String) := paren (keyword typeName)

def destination (v : Variable) : Read Unit := do
  guard v.pointer
  punct "*"
  keyword v.name

def issued (read : Read α) : Read α := do
  keyword "VV_IEEE_EVAL" <|> keyword "VV_IEEE_TRAPPING" <|>
    keyword "VV_IEEE_EVAL_WORD" <|> keyword "VV_IEEE_TRAPPING_WORD"
  paren read

def operand (params : List Variable) (i : Nat) : Read Unit := do
  let some v := params[i]? | failure
  let read := if v.pointer then paren (destination v) else keyword v.name
  issued read <|> read

def load (params : List Variable) (i : Nat) : Read Precision := do
  let p ← named Floating.Parser.loadType
  paren (operand params i)
  return p

def operandAt (params : List Variable) (i : Nat) (p : Precision) : Read Unit := do
  guard ((← load params i) = p)

def booleanReturn (value : Bool) : Read Unit := do
  keyword "return"
  keyword (if value then "true" else "false")
  punct ";"

def unsignedGuard (x : Read Unit) : Read Test := do
  x
  punct ">"
  keyword "UINT32_MAX"
  return .unsigned

def signedGuard (x : Read Unit) : Read Test := do
  paren do
    x
    punct "+"
    guard ((← u64) = 2147483648)
  punct ">"
  keyword "UINT32_MAX"
  return .shifted

def truncGuard (x : Read Unit) : Read Test := do
  x
  punct ">="
  let neg ← u64
  punct "||"
  paren do
    x
    punct ">="
    let pos ← u64
    punct "&&"
    x
    punct "<"
    let sign ← u64
    return .cut ⟨neg,pos,sign⟩

def guardCheck (input : Read Unit) : Read Test := do
  keyword "if"
  let test ← paren (signedGuard input <|> unsignedGuard input <|> truncGuard input)
  booleanReturn false
  return test

def integerInput : Read IntKind :=
  (do cast "int32_t"; cast "uint32_t"; return .i32) <|>
  (do cast "uint32_t"; return .u32) <|>
  (do cast "int64_t"; return .i64) <|> pure .u64

def integerOutput : Read IntKind := do
  cast "uint64_t"
  (do cast "int64_t"; cast "int32_t"; return .i32) <|>
  (do cast "int64_t"; return .i64) <|>
  (do cast "uint32_t"; return .u32) <|> pure .u64

def parameters : Read (String × List Variable) := do
  keyword "static"
  keyword "inline"
  let some (f,vs,tail) := Scalar.Parser.boolSignature .restricted (← get) | failure
  guard ((vs.zipIdx).all fun (v,i) => v.name == "a" ++ toString i)
  set tail
  return (f,vs)

def complete (read : Read α) (text : String) : Option α := do
  let (a, []) ← read.run (← Lexer.tokenize text) | none
  return a

end Reader

end Vive.C.Floating.Ambient
