-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker
import Vive.C.Views.Memory

namespace Vive.C.Views
open Scalar (Place Tokens)

private def member (field : String) (ts : Tokens) : Option (Place × Tokens) := do
  let (.load (.outer (.field p key)),rest) ← Scalar.Parser.head (2 * ts.length + 1) {} ts | none
  guard (key == field)
  return (p,rest)

/-- All repeated operands must refer to the same descriptors. -/
def comparison (make : Place → Place → Place → String → α) (ts : Tokens) : Option (α × Tokens) := do
  let (.outer dst,.symbol "=" :: ts) ← Scalar.Parser.object {} ts | none
  let (x,.symbol "==" :: ts) ← member "len" ts | none
  let (y,.symbol "&&" :: .symbol "(" :: .symbol "!" :: ts) ← member "len" ts | none
  let (empty,.symbol "||" :: .name "memcmp" :: .symbol "(" :: ts) ← member "len" ts | none
  let (left,.symbol "," :: ts) ← member "data" ts | none
  let (right,.symbol "," :: ts) ← member "data" ts | none
  let (count,.symbol ")" :: .symbol "==" :: .number 0 :: .symbol ")" :: .symbol ";" :: ts) ← member "len" ts | none
  guard (x = empty ∧ x = left ∧ x = count ∧ y = right)
  let (target,rest) ← Scalar.Parser.jump ts
  return (make dst x y target,rest)

/-- Unequal lengths and empty ranges bypass memcmp. Otherwise both
    complete ranges must be readable, including the final octet. -/
def equalBytes (m : Heap) (a b : Descriptor) : Option Bool := do
  let n := a.len.toNat
  if n ≠ b.len.toNat then return false
  if n = 0 then return true
  let a ← a.data
  let b ← b.data
  let x ← m[a.region]?
  let y ← m[b.region]?
  guard (a.offset + n ≤ x.size ∧ b.offset + n ≤ y.size)
  return (List.range n).all fun i => x[a.offset + i]! == y[b.offset + i]!

end Vive.C.Views
