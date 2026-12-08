-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks
import Vive.C.Scalar.Header.Tokens

namespace Vive.C.Objects.Bulk
open Scalar (Place Expr Tokens)

inductive Seed where
  | slot (ty : String)
  | literal (storage : Storage) (value : Scalar.Number)
  deriving DecidableEq, Repr

/-- The successful bulk branch jumps to the finish. Its fallback enters
    the physically adjacent label in this configured definition. -/
structure Gate where
  dst : Place
  src : Place
  index : Place
  limit : Expr
  width : Nat
  finish : String
  header : String
  fill : Option Seed := none
  deriving DecidableEq, Repr

private def descriptor (ts : Tokens) : Option (Place × Tokens) := do
  let (p,.symbol "," :: ts) ← Parser.field "data" ts | none
  let (q,.symbol "," :: ts) ← Parser.field "len" ts | none
  guard (p == q)
  return (p,ts)

private def operands (vars : Machine.Vars) : Tokens → Option (Place × Place × Option Seed × Tokens)
  | .name "if" :: .symbol "(" :: .name "vv_try_copy_range" :: .symbol "(" :: ts => do
    let (dst,ts) ← descriptor ts
    let (src,ts) ← descriptor ts
    return (dst,src,none,ts)
  | .symbol "{" :: .name "const" :: .name ty :: .name id :: .symbol "=" :: ts => do
    let (src,.symbol ";" :: .name "if" :: .symbol "(" :: .name "vv_try_fill_range" :: .symbol "(" :: ts) ←
      Parser.exterior ts | none
    let (dst,.symbol "&" :: .name ref :: .symbol "," :: ts) ← descriptor ts | none
    guard (id == ref && Scalar.Lexer.identifier id && !vars.any (·.name == id))
    guard (Machine.kind vars src == some ty)
    return (dst,src,some (.slot ty),ts)
  | _ => none

private def fixedTest (ts : Tokens) : Option (Place × Place × Expr × Tokens) := do
  let (idx,ts) ← Parser.exterior (← Scalar.Header.consume "if (" ts)
  let (stop,ts) ← Parser.operand (← Scalar.Header.consume "<" ts)
  let (fits,ts) ← Parser.operand (← Scalar.Header.consume "&&" ts)
  let (dst,ts) ← Parser.field "len" (← Scalar.Header.consume "<=" ts)
  let (count,ts) ← Parser.operand (← Scalar.Header.consume "&&" ts)
  let .literal .u64 n := stop | none
  guard (0 ≤ n && n < 2^64 && stop == fits && stop == count)
  return (idx,dst,stop,ts)

private def fixedValue (ts : Tokens) : Option (Storage × Scalar.Number × Tokens) := do
  let .name ty :: ts ← Scalar.Header.consume "<= SIZE_MAX / sizeof(" ts | none
  let storage ← Storage.named ty
  let ts ← Scalar.Header.consume (")) { const " ++ ty ++ " value =") ts
  let (.literal .u64 bits,ts) ← Parser.operand ts | none
  guard (0 ≤ bits && bits < 2^64)
  return (storage,⟨.u64,bits⟩,ts)

private def fixedStore (ts : Tokens) (dst idx : Place) (stop : Expr) : Option Tokens := do
  let (first,ts) ← Parser.exterior (← Scalar.Header.consume "; for (size_t j =" ts)
  let (last,ts) ← Parser.operand (← Scalar.Header.consume "; j <" ts)
  let (view,ts) ← Parser.field "data" (← Scalar.Header.consume "; ++j) memcpy(" ts)
  guard (first == idx && last == stop && view == dst)
  Scalar.Header.consume "+ j * sizeof(value), &value, sizeof(value));" ts

/-- Recover the typed store loop and the three terms of its preflight.
    Its local cursor and seed cannot hide any exterior worker operand. -/
private def parseFixed (vars : Machine.Vars) (ts : Tokens) (header : String) : Option Gate := do
  let (idx,dst,stop,ts) ← fixedTest ts
  let (storage,seed,ts) ← fixedValue ts
  let (cursor,ts) ← Parser.exterior (← fixedStore ts dst idx stop)
  let (end_,ts) ← Parser.operand (← Scalar.Header.consume "=" ts)
  let (finish,[.symbol "}"]) ← Scalar.Parser.jump (← Scalar.Header.consume ";" ts) | none
  guard (!vars.any (fun v => v.name == "j" || v.name == "value"))
  guard (idx == cursor && end_ == stop)
  return ⟨dst,dst,idx,stop,storage.width,finish,header,some (.literal storage seed)⟩

def parseGate (vars : Machine.Vars) (ts : Tokens) (header : String) : Option Gate := do
  if let some g := parseFixed vars ts header then return g
  let (dst,src,fill,ts) ← operands vars ts
  let (index,.symbol "," :: ts) ← Parser.exterior ts | none
  let (limit,.symbol "," :: ts) ← Parser.operand ts | none
  let (width,.symbol ")" :: .symbol ")" :: .symbol "{" :: ts) ← Parser.limit ts | none
  let (counter,.symbol "=" :: ts) ← Parser.exterior ts | none
  let (stop,.symbol ";" :: ts) ← Parser.operand ts | none
  let (finish,.symbol "}" :: rest) ← Scalar.Parser.jump ts | none
  guard (rest == if fill.isSome then [.symbol "}"] else [])
  guard (width > 0 && counter == index && stop == limit)
  return ⟨dst,src,index,limit,width.toNat,finish,header,fill⟩

def readGate (w : Worker) : Option (String × Gate) := do
  let vars := w.vars
  let gates := (w.blocks.zip w.blocks.tail).filterMap fun ((label,ts),(header,_)) =>
    (parseGate vars ts header).map (label,·)
  let [gate] := gates | none
  return gate

end Vive.C.Objects.Bulk
