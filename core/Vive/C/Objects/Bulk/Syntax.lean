-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks

namespace Vive.C.Objects.Bulk
open Scalar (Place Expr Tokens)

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
  deriving DecidableEq, Repr

private def descriptor (ts : Tokens) : Option (Place × Tokens) := do
  let (p,.symbol "," :: ts) ← Parser.field "data" ts | none
  let (q,.symbol "," :: ts) ← Parser.field "len" ts | none
  guard (p == q)
  return (p,ts)

def parseGate (ts : Tokens) (header : String) : Option Gate := do
  let .name "if" :: .symbol "(" :: .name "vv_try_copy_range" :: .symbol "(" :: ts := ts | none
  let (dst,ts) ← descriptor ts
  let (src,ts) ← descriptor ts
  let (index,.symbol "," :: ts) ← Parser.exterior ts | none
  let (limit,.symbol "," :: ts) ← Parser.operand ts | none
  let (width,.symbol ")" :: .symbol ")" :: .symbol "{" :: ts) ← Parser.limit ts | none
  let (counter,.symbol "=" :: ts) ← Parser.exterior ts | none
  let (stop,.symbol ";" :: ts) ← Parser.operand ts | none
  let (finish,[.symbol "}"]) ← Scalar.Parser.jump ts | none
  guard (width > 0 && counter == index && stop == limit)
  return ⟨dst,src,index,limit,width.toNat,finish,header⟩

def readGate (w : Worker) : Option (String × Gate) := do
  let gates := (w.blocks.zip w.blocks.tail).filterMap fun ((label,ts),(header,_)) =>
    (parseGate ts header).map (label,·)
  let [gate] := gates | none
  return gate

end Vive.C.Objects.Bulk
