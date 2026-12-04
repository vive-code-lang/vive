-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Factory.Workers

namespace Vive.C.Resources.Factory
open Objects.Machine (Code)
open Scalar (Tokens Place)
open Objects.Parser (exterior)

structure Leaf where
  element : String
  width : UInt64
  symbol : String
  destructor : String
  deriving Repr

private def initializer (input buffer : Place) (ts : Tokens) : Option (String × String × String) := do
  let .name "if" :: .symbol "(" :: .name "vv_buffer_init" :: .symbol "(" :: .symbol "&" :: ts := ts | none
  let (buf,.symbol "," :: ts) ← exterior ts | none
  let (arg,.symbol "," :: .name "sizeof" :: .symbol "(" :: .name elem :: .symbol ")" :: .symbol ")" ::
      .symbol ")" :: ts) ← exterior ts | none
  guard (decide (arg = input ∧ buf = buffer))
  let (yes,ts) ← Scalar.Parser.jump ts
  let (no,[]) ← Scalar.Parser.jump ts | none
  return (elem,yes,no)

private def observe (output buffer : Place) (ts : Tokens) : Option String := do
  let (dst,.symbol "=" :: ts) ← exterior ts | none
  let (src,.symbol ";" :: ts) ← Objects.Parser.field "cap" ts | none
  guard (decide (dst = output ∧ src = buffer))
  let (yes,[]) ← Scalar.Parser.jump ts | none
  return yes

private def free (buffer : Place) (ts : Tokens) : Option (String × String) := do
  let .name sym :: .symbol "(" :: .symbol "&" :: ts := ts | none
  let (arg,.symbol ")" :: .symbol ";" :: ts) ← exterior ts | none
  guard (decide (arg = buffer))
  let (next,[]) ← Scalar.Parser.jump ts | none
  return (sym,next)

/-- Follow initialization, capacity observation and destruction
    through the labels of the same buffer in the parsed C worker.
    The error edge exits before the capacity assignment. -/
def leaf (u : TranslationUnit) (c : Code) : Option Leaf := do
  let (arg,out) ← signature c
  let [buf] := c.worker.locals | none
  guard (buf.ty == "vv_buffer" && !buf.pointer && !buf.constant)
  let (elem,ok,fail) ← initializer arg buf.place (← c.worker.fetch c.worker.entry)
  let drop ← observe out buf.place (← c.worker.fetch ok)
  let (sym,done_) ← free buf.place (← c.worker.fetch drop)
  guard (ends c done_ fail)
  let shape ← Objects.layout c.registry elem
  guard (shape.size < 2^64)
  let text ← u.declarations.findSome? (Scalar.Header.source (fun _ => none) · sym "void")
  return ⟨elem,shape.size.toUInt64,sym,text⟩

def Leaf.run (f : Leaf) (header : String) (alloc : Growth.Reallocator) (n : UInt64) :=
  Growth.cycle header f.destructor f.symbol alloc n f.width (fun _ _ => none)

end Vive.C.Resources.Factory
