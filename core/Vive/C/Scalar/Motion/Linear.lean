-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Formula

/-! An affine word is the base times the scale plus the offset,
    with uint64_t arithmetic throughout. The offset in its asserted
    equation changes as the base and private word advance. -/
namespace Vive.C.Scalar.Motion

def literal (v : UInt64) := Expr.literal .u64 v.toNat

theorem literal_fit (v : UInt64) : CType.u64.Fits v.toNat := by
  change 0 ≤ (v.toNat : Int) ∧ (v.toNat : Int) ≤ 2^64-1
  have bound := v.toNat_lt
  omega

def bump (p : Place) (delta : UInt64) :=
  Action.assign (.outer p) (.binary .add (.load (.outer p)) (literal delta))

def amount? : Action → Option UInt64
  | .assign _ (.binary .add _ (.literal _ n)) => some n.toNat.toUInt64
  | _ => none

structure Linear where
  key : Place
  base : Place
  scale : UInt64
  offset : UInt64

def Linear.expr (f : Linear) :=
  Expr.binary .add (.binary .mul (.load (.outer f.base)) (literal f.scale)) (literal f.offset)

def Linear.memo (f : Linear) : Memo :=
  { key := f.key
    expr := f.expr
    safe := .binary (by decide) (.binary (by decide) (.input _) (.literal _ (literal_fit _)))
      (.literal _ (literal_fit _)) }

def Linear.read? (m : Memo) : Option Linear :=
  match m.expr with
  | .binary .add (.binary .mul (.load (.outer base)) (.literal _ k)) (.literal _ b) =>
    some ⟨m.key,base,k.toNat.toUInt64,b.toNat.toUInt64⟩
  | _ => none

def Linear.eval (f : Linear) (x : UInt64) := f.scale*x + f.offset
def Linear.rebase (f : Linear) (step : UInt64) := {f with offset := f.offset - f.scale*step}
def Linear.advance (f : Linear) (delta : UInt64) := {f with offset := f.offset + delta}

end Vive.C.Scalar.Motion
