-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Loops
import Vive.C.Views.Worker.Calls

namespace Vive.C.Objects
namespace Parser
open Scalar (Tokens Expr Place)
open Scalar.Parser (jump)

private def close (ts : Tokens) : Option String := do
  let (target,[]) ← jump ts | none
  return target

def read : Guard → Tokens → Option Fragment
  | g,.symbol "{" :: .name ty :: .name "value" :: .symbol ";" :: ts => do
    let (copies,ts) ← series move ts
    let (check,ts) ← validation predicate ts
    let (dst,.symbol "=" :: .name "value" :: .symbol ";" :: .symbol "}" :: ts) ← exterior ts | none
    return .read dst g ty copies check (← close ts)
  | g,.symbol "{" :: .name ty :: .symbol "*" :: .name "value" :: .symbol "=" ::
      .symbol "&" :: .name dst :: .symbol ";" :: ts => do
    let (copies,.symbol "}" :: ts) ← series move ts | none
    return .readLocal (.name dst) g ty copies (← close ts)
  | _,_ => none

def write : Guard → Tokens → Option Fragment
  | g,.symbol "{" :: .name ty :: .name "value" :: .symbol "=" :: ts => do
    let (src,.symbol ";" :: ts) ← exterior ts | none
    let (copies,.symbol "}" :: ts) ← series move ts | none
    return .write g (some (ty,src)) copies (← close ts)
  | g,ts => do
    let (copies,ts) ← series move ts
    return .write g none copies (← close ts)

def project (g : Guard) (ts : Tokens) : Option Fragment := do
  let (check,ts) ← validation inspection ts
  let (dst,ts) ← publication ts
  let (address,.symbol "," :: .number count :: .symbol "}" :: .symbol ";" :: ts) ← location ts | none
  guard (count < 2^63)
  return .project dst g check address count (← close ts)

def fill (ts : Tokens) : Option Fragment := do
  let ((id,n),ts) ← control ts
  let (.load (.outer (.field dst "data")),.symbol "[" :: .name i :: .symbol "]" :: .symbol "=" :: ts)
    ← Scalar.Parser.operand {names := [id]} ts | none
  guard (id == i)
  let (.outer src,.symbol ";" :: ts) ← Scalar.Parser.object {names := [id]} ts | none
  return .fill dst src n (← close ts)

private def address (view : Place) (off : Expr) (ts : Tokens) : Option Tokens := do
  let (source,.symbol "+" :: ts) ← field "data" ts | none
  let (start,ts) ← operand ts
  guard (source == view && start == off)
  return ts


private def consume : List String → Tokens → Option Tokens
  | [],ts => some ts
  | s::ss,.name k :: rest | s::ss,.symbol k :: rest => if s == k then consume ss rest else none
  | _,_ => none

private def capacity (src : Place) (off : Expr) (ts : Tokens) : Option (Expr × Tokens) := do
  let (count,.symbol ">" :: .symbol "(" :: ts) ← operand ts | none
  let (v,.symbol "-" :: ts) ← field "len" ts | none
  let (o,ts) ← operand ts
  guard (src == v && off == o)
  return (count,← consume [")"] ts)

private def alignment (src : Place) (off count : Expr) (ty : String) (ts : Tokens) : Option Tokens := do
  let (n,ts) ← operand ts
  guard (count == n)
  let ts ← consume ["&&","(","uintptr_t",")","("] ts
  let rest ← address src off ts
  consume [")","%","alignof","(",ty,")",")",")"] rest

private def descriptor (src : Place) (off count : Expr) (mode : Core.ObjectShape.OpenMode)
    (unit : Option String) (ts : Tokens) : Option (Publication × String × String) := do
  let (dst,.symbol "(" :: ts) ← publication ts | none
  let (nonempty,.symbol "?" :: ts) ← operand ts | none
  let ts ← address src off ts
  let (ty,ts) ← if mode = .fromBytes then pure (← unit,ts) else do
    let .name ty :: .symbol ")" :: rest ← consume ["*","sizeof","("] ts | none
    guard (unit.all (· == ty))
    pure (ty,rest)
  let .symbol ":" :: ts := ts | none
  let (empty,ts) ← field "data" ts
  let (length,ts) ← operand (← consume [")",",","(","size_t",")"] ts)
  guard (count == nonempty && src == empty && count == length)
  let ts ← if mode = .toBytes then consume ["*","sizeof","(",ty,")"] ts else pure ts
  return (dst,ty,← close (← consume ["}",";"] ts))

/-- A byte result scales both offset and length using the element type
    named in the overflow check. Every mode preserves the tested operands. -/
def window : Tokens → Option Fragment
  | .name "if" :: .symbol "(" :: ts => do
    let (off,.symbol ">" :: ts) ← operand ts | none
    let (src,.symbol "||" :: ts) ← field "len" ts | none
    let (count,ts) ← capacity src off ts
    let (mode,unit,ts) ← match ts with
      | .symbol ")" :: rest => pure (Core.ObjectShape.OpenMode.same,none,rest)
      | .symbol "||" :: rest => do
        let (n,rest) ← operand rest
        guard (n == count)
        let .name ty :: rest ← consume [">","SIZE_MAX","/","sizeof","("] rest | none
        pure (.toBytes,some ty,← consume [")",")"] rest)
      | _ => do
        let .name ty :: rest ← consume ["/","sizeof","("] ts | none
        let rest ← consume [")","||","("] rest
        pure (.fromBytes,some ty,← alignment src off count ty rest)
    let (no,ts) ← jump ts
    let (dst,ty,yes) ← descriptor src off count mode unit ts
    return .window dst src off count ty mode yes no
  | _ => none

private def reborrow (ts : Tokens) : Option Fragment := do
  let (.outer dst,.symbol "=" :: ts) ← Scalar.Parser.object {} ts | none
  let (arg,.symbol ";" :: ts) ← Views.Call.Parser.operand ts | none
  let yes ← close ts
  match arg with
  | .actual ⟨src,false⟩ => return .reborrow dst src false yes
  | .borrow false src => return .reborrow dst src true yes
  | _ => none

private def unread (ts : Tokens) : Option (Place × Tokens) := do
  let (src,.symbol ")" :: ts) ← exterior (← consume ["vv_compact_unread","(","&"] ts) | none
  return (src,ts)

def resident (ts : Tokens) : Option (Place × StorageRange × Tokens) := do
  if let some (src,.symbol "," :: .number n :: rest) := field "data" ts then return (src,.fixed n,rest)
  if let some (src,.symbol "?" :: rest) := field "len" ts then
    let (base,rest) ← field "data" rest
    let (count,rest) ← field "len" (← consume [":","NULL",","] rest)
    guard (src == base && src == count)
    return (src,.initialized,rest)
  let (src,ts) ← unread ts
  let ts ← consume ["?","(","const","uint8_t","*",")"] ts
  let (.field base "storage",.symbol "+" :: ts) ← field "data" ts | none
  let (pos,ts) ← field "read" ts
  let .name elem :: ts ← consume ["*","sizeof","("] ts | none
  let (count,ts) ← unread (← consume [")",":","NULL",","] ts)
  guard (src == base && src == pos && src == count)
  return (src,.unread elem,ts)

def whole (ts : Tokens) : Option Fragment := do
  let (⟨dst,"vv_slice"⟩,ts) ← publication ts | none
  let (src,range,.symbol "}" :: .symbol ";" :: ts) ← resident ts | none
  return .whole dst src range (← close ts)

def fragment (ts : Tokens) : Option Fragment :=
  match indexed ts with
  | some (g,rest) => read g rest <|> project g rest <|> write g rest
  | none => window ts <|> fill ts <|> reborrow ts <|> whole ts

def parse (text : String) := (Scalar.Lexer.tokenize text).bind fragment

end Parser

end Vive.C.Objects
