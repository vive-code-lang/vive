-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.ByteIO
import Vive.C.Scalar.Function
import Vive.C.Reader
import Vive.Source.Rows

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
  if text.contains '#' then lines [] (Source.Rows.fields text).toList else Scalar.Lexer.tokenize text

structure Address where
  view : Place
  displacement : Nat := 0
  slice : Bool := false
  deriving Repr, DecidableEq

def scope : Scalar.Parser.Scope := { names := ["offset","value","in_element","out_element"] }

private def pointer (ts : Tokens) : Option (Address × Tokens) := do
  let (slice,ts) := match ts with
    | .symbol "(" :: .symbol "(" :: .name "const" :: .name "uint8_t" :: .symbol "*" :: .symbol ")" :: rest => (true,rest)
    | _ => (false,ts)
  if let some (.load (.outer (.field p "data")),.symbol "+" :: .name "offset" :: tail) :=
      Scalar.Parser.operand scope ts then
    if slice then
      let .symbol ")" :: tail := tail | none
      return (⟨p,0,true⟩,tail)
    -- A closed pointer needs no arithmetic parser. Longer expressions can add a displacement.
    if tail.head? == some (.symbol ")") || tail.head? == some (.symbol ",") then
      return (⟨p,0,false⟩,tail)
  guard (!slice)
  let (expr,tail) ← Scalar.Parser.expression scope ts
  let (base,displacement) := match expr with
    | .binary .add e (.literal _ (.ofNat n)) => (e,n)
    | _ => (expr,0)
  let .binary .add (.load (.outer (.field p "data"))) (.load (.temp 0)) := base | none
  return (⟨p,displacement,false⟩,tail)

private def lane (writing : Bool) (ts : Tokens) : Option ((Address × Lane) × Tokens) := do
  let (shifted,ts) ← match writing,ts with
    | true,.symbol "(" :: ts => some (false,ts)
    | false,.symbol "(" :: .name "uint64_t" :: .symbol ")" :: .symbol "(" :: ts => some (false,ts)
    | false,.symbol "(" :: .symbol "(" :: .name "uint64_t" :: .symbol ")" :: .symbol "(" :: ts => some (true,ts)
    | _,_ => none
  let (p,.symbol ")" :: .symbol "[" :: .number i :: .symbol "]" :: ts) ← pointer ts | none
  let (shift,ts) ← if writing then do
      let .symbol "=" :: .symbol "(" :: .name "uint8_t" :: .symbol ")" :: ts := ts | none
      match ts with
      | .name "value" :: .symbol ";" :: ts => some (0,ts)
      | .symbol "(" :: .name "value" :: .symbol ">>" :: .number s :: .symbol ")" :: .symbol ";" :: ts => some (s,ts)
      | _ => none
    else if shifted then do
      let .symbol "<<" :: .number s :: .symbol ")" :: ts := ts | none
      some (s,ts)
    else some (0,ts)
  return ((p,⟨i,shift⟩),ts)

private def portable (writing : Bool) : Fuel → Read (Address × List Lane)
  | .done => failure
  | .more next => do
    let (addr,item) ← lane writing
    if writing then
      unless (← get).head? == some (.symbol "(") do return (addr,[item])
    else
      if ← Read.accept ";" then return (addr,[item])
      Read.skip "|"
    let (base,lanes) ← portable writing (next ())
    guard (addr == base)
    return (addr,item::lanes)

private def width? : String → Option Width
  | "uint16_t" => some .w16
  | "uint32_t" => some .w32
  | "uint64_t" => some .w64
  | _ => none

private def conversion (name : String) (w : Width) : Read Unit := do
  Read.equal Read.named name
  Read.equal (Read.after "(" Read.number) (w.bytes * 8)

private def native (writing : Bool) (name : String) : Read (Width × Address) := do
  let ty ← Read.named
  let some w := width? ty | failure
  if writing then
    Read.skip "out_element ="
    conversion name w
    Read.equal (Read.after ", (" Read.named) ty
    let p ← Read.after ")value); (memcpy)(" pointer
    Read.skip ", &out_element, sizeof out_element);"
    return (w,p)
  let p ← Read.after "in_element; (memcpy)(&in_element," pointer
  Read.skip ", sizeof in_element); uint64_t value ="
  conversion name w
  Read.skip ", in_element);"
  return (w,p)

private def alternative (writing : Bool) (ts : Tokens) : Option (Option (Word × Address) × Tokens) := do
  let (big,rest) ← match ts with
    | .symbol "#ifdef VV_LITTLE_WORD" :: rest => pure (false,rest)
    | .symbol "#ifdef VV_BIG_WORD" :: rest => pure (true,rest)
    | _ => return (none,ts)
  let name := if big then "VV_BIG_WORD" else "VV_LITTLE_WORD"
  let ((w,p),.symbol "#else" :: rest) ← native writing name rest | none
  return (some (⟨w,big⟩,p),rest)

def element (slice writing : Bool) : Read (Address × Program) := do
  let alt ← alternative writing
  unless writing do Read.skip "uint64_t value ="
  let (p,lanes) ← portable writing (.length (← get))
  guard (p.slice == slice)
  if let some (copy,base) := alt then
    guard (p == base)
    Read.equal Read.next (.symbol "#endif")
    return (p,⟨lanes,some copy⟩)
  return (p,⟨lanes,none⟩)

end Vive.C.Views.Packed
