-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.ByteIO
import Vive.C.Scalar.Function
import Vive.C.Scalar.Parser

/-! Parse the two preprocessor arms of a packed element operation.
    A single pointer must supply every byte lane and the typed copy. -/
namespace Vive.C.Views.Packed
open Core (ByteLayout)
open Scalar (Expr Place Token Tokens)
open ByteIO (Program Word Lane Width)

private def lines (rev : List Tokens) : List String → Option Tokens
  | [] => some rev.reverse.flatten
  | a@"#ifdef __clang__" :: b@"#pragma clang loop vectorize(assume_safety)" ::
    c@"#elif defined(__GNUC__)" :: d@"#pragma GCC ivdep" :: e@"#endif" :: rest =>
    lines ([a,b,c,d,e].map Token.symbol :: rev) rest
  | line :: rest => do
    let ts ← match line with
      | "#if !defined(VV_LANES_PORTABLE) && VV_HAS_BUILTIN(__builtin_shufflevector)"
      | "#ifdef VV_LITTLE_WORD" | "#ifdef VV_BIG_WORD" | "#else" | "#endif" => some [Token.symbol line]
      | _ => Scalar.Lexer.tokenize line
    lines (ts :: rev) rest

/-- Retain element directives and the complete vectorization hint as
    tokens. Reading a different label does not certify a hinted loop. -/
def tokens (text : String) : Option Tokens := do
  let text ← Scalar.Lexer.functionSource text
  if text.contains '#' then lines [] (text.splitOn "\n") else Scalar.Lexer.tokenize text

structure Address where
  view : Place
  displacement : Nat := 0
  slice : Bool := false
  deriving Repr, DecidableEq

def scope : Scalar.Parser.Scope := { names := ["offset","value","in_element","out_element"] }

private def pointer (ts : Tokens) : Option (Address × Tokens) := do
  if let .symbol "(" :: .symbol "(" :: .name "const" :: .name "uint8_t" :: .symbol "*" :: .symbol ")" :: rest := ts then
    let (.load (.outer (.field p "data")),.symbol "+" :: .name "offset" :: .symbol ")" :: tail) ←
      Scalar.Parser.operand scope rest | none
    return (⟨p,0,true⟩,tail)
  let (expr,tail) ← Scalar.Parser.expression scope ts
  let (base,displacement) := match expr with
    | .binary .add e (.literal _ (.ofNat n)) => (e,n)
    | _ => (expr,0)
  let .binary .add (.load (.outer (.field p "data"))) (.load (.temp 0)) := base | none
  return (⟨p,displacement,false⟩,tail)

private def raw : Tokens → Option (Address × Nat × Tokens)
  | .symbol "(" :: .name "uint64_t" :: .symbol ")" :: .symbol "(" :: ts => do
    let (p,.symbol ")" :: .symbol "[" :: .number i :: .symbol "]" :: rest) ← pointer ts | none
    return (p,i,rest)
  | _ => none

private def loadLane : Tokens → Option (Address × Lane × Tokens)
  | .symbol "(" :: .symbol "(" :: ts => do
    let (p,i,.symbol "<<" :: .number shift :: .symbol ")" :: rest) ← raw (.symbol "(" :: ts) | none
    return (p,⟨i,shift⟩,rest)
  | ts => do
    let (p,i,rest) ← raw ts
    return (p,⟨i,0⟩,rest)

private def storeLane : Tokens → Option (Address × Lane × Tokens)
  | .symbol "(" :: ts => do
    let (p,.symbol ")" :: .symbol "[" :: .number i :: .symbol "]" :: .symbol "=" ::
      .symbol "(" :: .name "uint8_t" :: .symbol ")" :: rest) ← pointer ts | none
    match rest with
    | .name "value" :: .symbol ";" :: tail => return (p,⟨i,0⟩,tail)
    | .symbol "(" :: .name "value" :: .symbol ">>" :: .number shift :: .symbol ")" :: .symbol ";" :: tail =>
      return (p,⟨i,shift⟩,tail)
    | _ => none
  | _ => none

private def portable (writing : Bool) : Nat → Tokens → Option (Address × List Lane × Tokens)
  | 0,_ => none
  | k+1,ts => do
    let (addr,lane,rest) ← if writing then storeLane ts else loadLane ts
    let more ← match writing,rest with
      | false,.symbol ";" :: tail => return (addr,[lane],tail)
      | false,.symbol "|" :: tail => pure tail
      | false,_ => none
      | true,.symbol "(" :: _ => pure rest
      | true,_ => return (addr,[lane],rest)
    let (base,lanes,tail) ← portable writing k more
    guard (addr == base)
    return (addr,lane::lanes,tail)

private def width? : String → Option Width
  | "uint16_t" => some .w16
  | "uint32_t" => some .w32
  | "uint64_t" => some .w64
  | _ => none

private def nativeLoad (name : String) : Tokens → Option (Width × Address × Tokens)
  | .name type :: .name "in_element" :: .symbol ";" :: .symbol "(" :: .name "memcpy" :: .symbol ")" ::
      .symbol "(" :: .symbol "&" :: .name "in_element" :: .symbol "," :: ts => do
    let w ← width? type
    let (p,.symbol "," :: .name "sizeof" :: .name "in_element" :: .symbol ")" :: .symbol ";" ::
      .name "uint64_t" :: .name "value" :: .symbol "=" :: .name conv :: .symbol "(" :: .number bits ::
      .symbol "," :: .name "in_element" :: .symbol ")" :: .symbol ";" :: rest) ← pointer ts | none
    guard (name == conv && bits == w.bytes * 8)
    return (w,p,rest)
  | _ => none

private def nativeStore (name : String) : Tokens → Option (Width × Address × Tokens)
  | .name type :: .name "out_element" :: .symbol "=" :: .name conv :: .symbol "(" :: .number bits ::
      .symbol "," :: .symbol "(" :: .name dst :: .symbol ")" :: .name "value" :: .symbol ")" ::
      .symbol ";" :: .symbol "(" :: .name "memcpy" :: .symbol ")" :: .symbol "(" :: ts => do
    let w ← width? type
    guard (name == conv && type == dst && bits == w.bytes * 8)
    let (p,.symbol "," :: .symbol "&" :: .name "out_element" :: .symbol "," :: .name "sizeof" ::
      .name "out_element" :: .symbol ")" :: .symbol ";" :: rest) ← pointer ts | none
    return (w,p,rest)
  | _ => none

private def alternative (writing : Bool) (ts : Tokens) : Option (Option (Word × Address) × Tokens) := do
  let (big,rest) ← match ts with
    | .symbol "#ifdef VV_LITTLE_WORD" :: rest => pure (false,rest)
    | .symbol "#ifdef VV_BIG_WORD" :: rest => pure (true,rest)
    | _ => return (none,ts)
  let name := if big then "VV_BIG_WORD" else "VV_LITTLE_WORD"
  let (w,p,.symbol "#else" :: rest) ← (if writing then nativeStore name rest else nativeLoad name rest) | none
  return (some (⟨w,big⟩,p),rest)

def elementFrom (slice writing : Bool) (ts : Tokens) : Option (Address × Program × Tokens) := do
  let (alt,ts) ← alternative writing ts
  let ts ← match writing,ts with
    | true,_ => pure ts
    | false,.name "uint64_t" :: .name "value" :: .symbol "=" :: rest => pure rest
    | false,_ => none
  let (p,lanes,rest) ← portable writing ts.length ts
  guard (p.slice == slice)
  match alt,rest with
  | none,rest => return (p,⟨lanes,none⟩,rest)
  | some (copy,base),.symbol "#endif" :: tail =>
    guard (p == base)
    return (p,⟨lanes,some copy⟩,tail)
  | _,_ => none

def element (writing : Bool) (ts : Tokens) := elementFrom false writing ts

end Vive.C.Views.Packed
