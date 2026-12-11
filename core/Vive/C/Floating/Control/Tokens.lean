-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Tokens
import Vive.C.Floating.Control.Model
import Vive.C.Floating.Header.Cast
import Vive.Core.ByteLiterals.Decode

/-!
# Reading the active IEEE control helper definitions

The header selector records each active include and its macro
environment. The control source is read with the compiler and
architecture definitions present at its first inclusion. The
control-token reader preserves each inline assembly string and
uses the ordinary C tokens for its bindings and expressions.
The recognized numeric literals are nonnegative decimal or
hexadecimal values, with an optional unsigned suffix.
-/

namespace Vive.C.Floating.Control

open Header (Profile Source)
open Scalar (Token Tokens)

def select (p : Profile) (ieee control : String) : Option Source := do
  let src ← Header.select p ieee
  let defines ← src.includes.lookup "\"ieee_control.h\""
  let selected ← Header.selectFrom p defines control
  return {selected with names := src.names ++ selected.names}

def natural? (text : String) : Option Nat := do
  if text.startsWith "0x" || text.startsWith "0X" then
    let digits := text.drop 2
    guard (!digits.isEmpty)
    let mut n := 0
    for c in digits.toList do
      let d ← Core.ByteLiterals.hex c
      n := n*16+d
    return n
  guard (!text.startsWith "0" || text.length == 1)
  text.toNat?

private def token (s : String) : Option String := do
  unless s.front.isDigit do return s
  let unsigned := s.endsWith "u" || s.endsWith "U"
  let n ← natural? (if unsigned then s.dropRight 1 else s)
  -- Preserve the values of the uint32 and int constants tested by
  -- the control grammar. Shifted uint64 values use UINT64_C.
  guard (n < 2^32)
  return toString n ++ if unsigned then "UL" else ""

private def ordinary (s : String) : Option Tokens := do
  let mut code := ""
  let mut word := ""
  for c in s.toList do
    if c.isAlphanum || c == '_' then word := word.push c
    else
      code := (code ++ (← token word)).push c
      word := ""
  Scalar.Lexer.tokenize (code ++ (← token word))

def tokens (source : Source) (text : String) : Option Tokens := do
  let mut quoted := false
  let mut out := []
  for block in text.splitOn "\"" do
    if quoted then out := out ++ [.name ("\"" ++ block ++ "\"")]
    else out := out ++ (← ordinary block)
    quoted := !quoted
  guard quoted
  guard (out.all fun | .name n => !source.names.contains n | _ => true)
  return out

/-- Recognize the declared result type, parameter tokens and the
    closing brace. The remaining tokens form the entire helper body. -/
def body (src : Source) (name returns : String) (params : Tokens) : Option Tokens := do
  let ts ← tokens src (← src.functionText name)
  let .name "static" :: .name "inline" :: .name ty :: .name fn :: .symbol "(" :: rest := ts | none
  guard (ty == returns && fn == name)
  let .symbol ")" :: .symbol "{" :: rest ← Tokens.dropPrefix? rest params | none
  guard (rest.getLast? == some (.symbol "}"))
  return rest.dropLast

def emptyParams (src : Source) (name returns : String) := body src name returns [.name "void"]

end Vive.C.Floating.Control
