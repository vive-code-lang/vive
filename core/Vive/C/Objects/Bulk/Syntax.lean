-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks

namespace Vive.C.Objects.Bulk
open Scalar (Place Expr Tokens)

inductive Seed where
  | slot (ty : String)
  | literal (storage : Storage) (value : Scalar.Number)
  deriving DecidableEq, Repr

/-- Member copies, an optional scratch assignment and the next label
    following a nonempty run of stores. -/
structure Paint where
  seed : Seed
  temp : Option Place
  next : String
  moves : Copies
  deriving DecidableEq, Repr

/-- A declined gate enters the adjacent checked header. -/
structure Gate where
  dst : Place
  src : Place
  index : Place
  limit : Expr
  width : Nat
  finish : String
  header : String
  fill : Option Paint := none
  deriving DecidableEq, Repr

open Read

private def descriptor : Read Place := do
  let p ← Parser.field "data"
  guard (p == (← after "," (Parser.field "len")))
  skip ","
  return p

private def seed (vars : Machine.Vars) (dst : Place) (ty : String) : Read (Place × Seed) := do
  match ← after "value =" Parser.operand with
  | .literal .u64 bits =>
    let some kind := Storage.named ty | failure
    return (dst,.literal kind ⟨.u64,bits⟩)
  | .load (.outer src) =>
    guard (Machine.kind vars src == some ty)
    return (src,.slot ty)
  | _ => failure

private def fillStore (dst idx : Place) (l : Layout) (avoid : List String) : Read Copies := do
  equal (after "; for (size_t j =" Parser.exterior) idx
  let body ← after "; j < stop; ++j) {" (Parser.series Parser.move)
  skip "}"
  let g : Guard := ⟨⟨dst,.load (.outer (.name "j"))⟩,""⟩
  let some moves := body.compile avoid (Move.compile l false l.name g value) | failure
  return moves

private def clip : Read (Place × Expr × String × Place) := do
  let idx ← after "if (" Parser.exterior
  let stop ← after ">=" Parser.operand
  let finish ← target ")"
  equal (after "if (" Parser.exterior) idx
  let dst ← after "<" (Parser.field "len")
  equal (after ") { const uint64_t stop =" Parser.operand) stop
  equal (after "<=" (Parser.field "len")) dst
  equal (after "?" Parser.operand) stop
  equal (after ":" (Parser.field "len")) dst
  return (idx,stop,finish,dst)

/-- Check the empty-range edge, the clipped limit and the typed stores.
    The declaration supplies the element width and member offsets. -/
private def fill (h : Machine.Code) (header : String) : Read Gate := do
  let (idx,stop,finish,dst) ← clip
  let ty ← after "; const" named
  let some l := layout h.registry ty | failure
  let (src,input) ← seed h.worker.vars dst ty
  let names := h.worker.vars.map Variable.name
  let locals := ["j","value","stop"]
  guard (!names.any locals.contains)
  let moves ← fillStore dst idx l (ty :: "memcpy" :: "size_t" :: locals ++ names)
  let first ← Parser.exterior
  let temp ← if first == idx then pure none else do
    guard (Machine.kind h.worker.vars first == some ty)
    equal (after "= value;" Parser.exterior) idx
    pure (some first)
  let next ← target "= stop;"
  skip "}"
  return ⟨dst,src,idx,stop,l.size,finish,header,some ⟨input,temp,next,moves⟩⟩

private def copy (header : String) : Read Gate := do
  let dst ← after "if (vv_try_copy_range(" descriptor
  let src ← descriptor
  let index ← Parser.exterior
  let limit ← after "," Parser.operand
  let width ← after "," Parser.limit
  equal (after ")) {" Parser.exterior) index
  equal (after "=" Parser.operand) limit
  let finish ← target ";"
  skip "}"
  guard (width > 0)
  return ⟨dst,src,index,limit,width.toNat,finish,header,none⟩

def parseGate (h : Machine.Code) (ts : Tokens) (header : String) :=
  match ts with
  | .name "if" :: .symbol "(" :: .name "vv_try_copy_range" :: _ => complete (copy header) ts
  | .name "if" :: _ => complete (fill h header) ts
  | _ => none

def readGate (h : Machine.Code) : Option (String × Gate) := do
  let w := h.worker
  let gates := (w.blocks.zip w.blocks.tail).filterMap fun ((label,ts),(header,_)) =>
    (parseGate h ts header).map (label,·)
  let [gate] := gates | none
  return gate

end Vive.C.Objects.Bulk
