-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks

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

open Read

private def descriptor : Read Place := do
  let p ← Parser.field "data"
  guard (p == (← after "," (Parser.field "len")))
  skip ","
  return p

private def operands (vars : Machine.Vars) : Read (Place × Place × Option Seed) := do
  if ← accept "if (vv_try_copy_range(" then return (← descriptor,← descriptor,none)
  let ty ← after "{ const" named
  let id ← named
  let src ← after "=" Parser.exterior
  let dst ← after "; if (vv_try_fill_range(" descriptor
  let ref ← after "&" named
  skip ","
  guard (id == ref && Scalar.Lexer.identifier id && !vars.any (·.name == id))
  guard (Machine.kind vars src == some ty)
  return (dst,src,some (.slot ty))

@[inline] private def unsigned (s : String) : Read Int := do
  let n ← after s Parser.limit
  guard (n ≥ 0)
  return n

private def fixedTest : Read (Place × Place × Int) := do
  let idx ← after "if (" Parser.exterior
  let stop ← unsigned "<"
  equal (unsigned "&&") stop
  let dst ← after "<=" (Parser.field "len")
  equal (unsigned "&&") stop
  return (idx,dst,stop)

private def fixedValue : Read (Storage × Scalar.Number) := do
  let ty ← after "<= SIZE_MAX / sizeof(" named
  let some storage := Storage.named ty | failure
  equal (after ")) { const" named) ty
  return (storage,⟨.u64,← unsigned "value ="⟩)

private def fixedStore (dst idx : Place) (stop : Int) : Read Unit := do
  equal (after "; uint8_t *bytes =" (Parser.field "data")) dst
  equal (after "; for (size_t j =" Parser.exterior) idx
  equal (unsigned "; j <") stop
  skip "; ++j) memcpy(bytes + j * sizeof(value), &value, sizeof(value));"

/-- Recover the typed store loop and the three terms of its preflight.
    Its local declarations cannot hide any exterior worker operand. -/
private def fixed (vars : Machine.Vars) (header : String) : Read Gate := do
  let (idx,dst,stop) ← fixedTest
  let (storage,seed) ← fixedValue
  fixedStore dst idx stop
  equal Parser.exterior idx
  equal (unsigned "=") stop
  let finish ← target ";"
  skip "}"
  guard (!vars.any (fun v => ["j","value","bytes"].contains v.name))
  return ⟨dst,dst,idx,.literal .u64 stop,storage.width,finish,header,some (.literal storage seed)⟩

private def range (vars : Machine.Vars) (header : String) : Read Gate := do
  let (dst,src,fill) ← operands vars
  let index ← Parser.exterior
  let limit ← after "," Parser.operand
  let width ← after "," Parser.limit
  let counter ← after ")) {" Parser.exterior
  let stop ← after "=" Parser.operand
  let finish ← target ";"
  skip "}"
  if fill.isSome then skip "}"
  guard (width > 0 && counter == index && stop == limit)
  return ⟨dst,src,index,limit,width.toNat,finish,header,fill⟩

def parseGate (vars : Machine.Vars) (ts : Tokens) (header : String) :=
  match ts with
  | .name "if" :: .symbol "(" :: .name "vv_try_copy_range" :: _ | .symbol "{" :: _ =>
    complete (range vars header) ts
  | .name "if" :: _ => complete (fixed vars header) ts
  | _ => none

def readGate (w : Worker) : Option (String × Gate) := do
  let vars := w.vars
  let gates := (w.blocks.zip w.blocks.tail).filterMap fun ((label,ts),(header,_)) =>
    (parseGate vars ts header).map (label,·)
  let [gate] := gates | none
  return gate

end Vive.C.Objects.Bulk
