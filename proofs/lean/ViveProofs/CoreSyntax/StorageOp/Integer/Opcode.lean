-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

/-! Distinguish range-checked shifts from modular shifts, and
    retain the exact spelling selected by integer dispatch. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core

def spelling : IntFn → String
  | .set => "int.set"
  | .cast => "int.cast"
  | .bits => "int.bits"
  | .add => "int.add"
  | .sub => "int.sub"
  | .mul => "int.mul"
  | .div => "int.div"
  | .rem => "int.rem"
  | .neg => "int.neg"
  | .wrapAdd => "int.wrap_add"
  | .wrapSub => "int.wrap_sub"
  | .wrapMul => "int.wrap_mul"
  | .band => "int.and"
  | .bor => "int.or"
  | .xor => "int.xor"
  | .shiftL => "int.shift_left"
  | .shiftR => "int.shift_right"
  | .shl => "int.shl"
  | .shr => "int.shr"
  | .eq => "int.eq"
  | .lt => "int.lt"
  | .le => "int.le"

theorem parse_iff : IntFn.parse? k = some op ↔ k = spelling op := by
  constructor
  · unfold IntFn.parse?
    split <;> intro h <;> cases h <;> rfl
  · rintro rfl
    cases op <;> rfl

end ViveProofs.CoreSyntax.StorageOp.Integer
