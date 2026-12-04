-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Shape
import Vive.C.Floating.Ambient.Reader

/-!
# Typed names used by a native arithmetic-region helper

Integer indices distinguish the shape lengths, backing pointers,
input values, and output objects. Exact suffix checks retain
identity when two names would otherwise denote the same number.
-/

namespace Vive.C.Views.Region

open Floating.Ambient.Reader
open IEEE

namespace Parser

def numeric (stem : String) (s : String) : Option Nat := do
  let i ← (s.drop stem.length).toNat?
  guard (stem ++ toString i == s)
  return i

def indexed (stem : String) : Read Nat := named (numeric stem)
def index := indexed "v"
def same (stem : String) (i : Nat) := keyword (stem ++ toString i)
def reg (i : Nat) := same "v" i

def word : Read UInt64 := UInt64.ofNat <$> u64

/-- Consume fixed punctuation and identifiers up to the next operand. -/
def expect (fragment : String) : Read Unit := do
  let some ts := Scalar.Lexer.tokenize fragment | failure
  let src ← get
  guard (src.take ts.length == ts)
  set (src.drop ts.length)

private def manyAux (read : Read α) : Nat → Read (List α)
  | 0 => pure []
  | fuel+1 => do
    let some a ← (some <$> read) <|> pure none | return []
    return a :: (← manyAux read fuel)

def many (read : Read α) : Read (List α) := do manyAux read (← get).length

private def formal : Read (Kind × Nat) := do
  match ← name with
  | "size_t" => return (.length,← indexed "n")
  | "const" =>
    keyword "uint8_t"
    punct "*"
    return (.data,← indexed "p")
  | "float" => return (.scalar .binary32,← index)
  | "double" => return (.scalar .binary64,← index)
  | "uint32_t" =>
    punct "*"
    return (.output .binary32,← indexed "out")
  | "uint64_t" =>
    (do punct "*"; return (.output .binary64,← indexed "out")) <|> (do return (.word,← index))
  | _ => failure

def unique (ids : List Nat) : Bool := ids.eraseDups == ids

def declaration : Read (String × Params) := do
  keyword "static"
  keyword "VV_IEEE_NATIVE_LEAF"
  keyword "bool"
  let f ← name
  let params ← paren do
    let first ← formal
    return first :: (← many (punct "," *> formal))
  guard (unique (params.map Prod.snd))
  punct "{"
  return (f,params)

def inside (params : Params) (k : Kind) (i : Nat) : Read Unit := do guard ((k,i) ∈ params)

def integer (params : Params) : Read Integer :=
  (.literal <$> word) <|> do
    let i ← index
    inside params .word i
    return .port i

def advance (i : Nat) := expect s!"v{i} = v{i} + UINT64_C(1);"

def finishLabel := expect "goto finished; finished:"
def finished := expect "return true; }"

end Parser

end Vive.C.Views.Region
