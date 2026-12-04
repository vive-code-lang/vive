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
  fill : Option String := none
  deriving DecidableEq, Repr

private def descriptor (ts : Tokens) : Option (Place × Tokens) := do
  let (p,.symbol "," :: ts) ← Parser.field "data" ts | none
  let (q,.symbol "," :: ts) ← Parser.field "len" ts | none
  guard (p == q)
  return (p,ts)

private def operands (vars : Machine.Vars) : Tokens → Option (Place × Place × Option String × Tokens)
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
    return (dst,src,some ty,ts)
  | _ => none

def parseGate (vars : Machine.Vars) (ts : Tokens) (header : String) : Option Gate := do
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
