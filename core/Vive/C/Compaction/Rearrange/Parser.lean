-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Parser

/-! Specialize the typed exchange parser to two indexed positions in
one buffer, addressed by the reverse worker's cursor variables. -/
namespace Vive.C.Compaction.Rearrange
open Scalar (Tokens Place)

structure Swap where
  object : Place
  left : Place
  right : Place
  exchange : Exchange
  deriving DecidableEq, Repr

private def bound : Scalar.Expr → Option (Place × Place)
  | .binary .lt (.load (.outer i)) (.load (.outer (.field buf "len"))) => some (buf,i)
  | _ => none

private def limits : C.Exchange.Condition → Option (Place × Place × Place)
  | .compare (.andAlso l r) => do
    let (buf,i) ← bound l
    let (other,j) ← bound r
    guard (buf = other)
    return (buf,i,j)
  | _ => none

private def extract (buf i j : Place) : C.Exchange.Body → Option Exchange
  | .single ps => do
    let .cell (some ty) .. := (← ps.head?).left.root | none
    let from_ := C.Exchange.Root.cell (some ty) buf (.load (.outer i))
    let to_ := C.Exchange.Root.cell (some ty) buf (.load (.outer j))
    let leaves ← ps.mapM fun p => do
      guard (p.left.root = from_ ∧ p.right.root = to_ ∧ p.left.path = p.right.path)
      return Leaf.mk p.left.path p.type_ p.pointer
    return ⟨ty,leaves⟩
  | _ => none

def readSwap (ts : Tokens) : Option (Swap × String × String × Tokens) := do
  let (block,ts) ← C.Exchange.Parser.statement ts
  let (buf,i,j) ← limits block.guard_
  let ex ← extract buf i j block.body
  return (⟨buf,i,j,ex⟩,block.yes,block.no,ts)

end Vive.C.Compaction.Rearrange
