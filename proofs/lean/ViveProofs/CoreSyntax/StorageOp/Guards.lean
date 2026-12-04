-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

/-! Resolution guards either reject with the supplied message
    or continue to the rest of the operand reader. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core (Result)

theorem refused_bind (f : α → Result β) (err : String) : (throw err >>= f) = .error err := rfl

theorem forbid {bad : Prop} [Decidable bad] (e : String) (next : Result α) :
    (if bad then Except.error e else next) = .ok v ↔ ¬bad ∧ next = .ok v := by
  by_cases h : bad <;> simp [h]

theorem require {good : Prop} [Decidable good] (e : String) (next : Result α) :
    (if good then next else Except.error e) = .ok v ↔ good ∧ next = .ok v := by
  by_cases h : good <;> simp [h]

end ViveProofs.CoreSyntax.StorageOp
