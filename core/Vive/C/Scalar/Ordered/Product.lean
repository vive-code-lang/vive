-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Known
import Vive.C.Scalar.WordProduct

/-! A counted loop bounds its index in the body. A product of
    the index and a literal then has a zero high half when the
    corresponding product at the upper bound fits in one word. -/
namespace Vive.C.Scalar.Ordered
open Motion (literal Fixed Memo)

structure ProductBound where
  clock : Clock
  limit : UInt64
  factor : UInt64
  left : Bool
  dst : Place
  next : String

def ProductBound.expr (p : ProductBound) :=
  let x := readWord p.clock.index
  let y := literal p.factor
  WordProduct.high (if p.left then WordProduct.full y x else WordProduct.full x y)

def ProductBound.block (p : ProductBound) := Block.transfer ⟨[],[.assign (.outer p.dst) p.expr],p.next⟩
def ProductBound.memo (p : ProductBound) := (Fixed.mk p.dst 0).memo

abbrev ProductBound.Valid (p : ProductBound) (m : Option Mark) (w : Worker) (b : Block) :=
  m = p.clock.mark .body ∧ p.clock.limit = literal p.limit ∧ p.factor.toNat * p.limit.toNat < 2^64 ∧
  (w.vars[w.address p.dst]?).map Variable.ty = some .u64 ∧ b = p.block

private def factor? : Expr → Option (Bool × UInt64)
  | .cast _ (.binary .shr (.binary .mul (.cast _ (.cast _ (.literal _ k))) _) _) => some (true,k.toNat.toUInt64)
  | .cast _ (.binary .shr (.binary .mul _ (.cast _ (.literal _ k))) _) => some (false,k.toNat.toUInt64)
  | _ => none

private def candidate (m : Option Mark) (b : Block) : Option ProductBound := do
  let .transfer ⟨[],[.assign (.outer dst) e],next⟩ := b | none
  let (left,factor) ← factor? e
  let clock := (← m).clock
  let .literal _ bound := clock.limit | none
  return ⟨clock,bound.toNat.toUInt64,factor,left,dst,next⟩

def ProductBound.read (m : Option Mark) (w : Worker) (b : Block) : Option {p // ProductBound.Valid p m w b} := do
  let p ← candidate m b
  if h : p.Valid m w b then some ⟨p,h⟩ else none

def bounded? (m : Option Mark) (w : Worker) (b : Block) : Option Memo :=
  (ProductBound.read m w b).map (·.val.memo)

end Vive.C.Scalar.Ordered
