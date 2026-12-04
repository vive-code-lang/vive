-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Roles
import Vive.Source.Word

/-! The static shift width is the decimal spelling of the
    corresponding word width. -/
namespace ViveProofs.CoreSyntax.StorageOp.WordOp
open Vive.Core.IR

def Width (s : String) (w : WordWidth) := s = toString w.bits

theorem width_iff : WordWidth.parseBits s = .ok w ↔ Width s w := by
  constructor
  · unfold WordWidth.parseBits; split <;> intro h <;> cases h <;> rfl
  · intro h; rw [h]; cases w <;> rfl

theorem Width.valid (h : Width s w) : Role.width.valid s := by
  rw [h]; left; cases w <;> decide

end ViveProofs.CoreSyntax.StorageOp.WordOp
