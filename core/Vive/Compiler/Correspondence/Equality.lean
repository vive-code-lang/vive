-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Slot
import Vive.Core.IR.Grants
import Vive.Core.IR.Operation
import Vive.Core.IR.WordEquality
import Vive.Core.Typing.Objects

namespace Vive.Core

deriving instance DecidableEq for PlacePath, RefRelation, WordTable
deriving instance DecidableEq for IntFn, IntOp, OpenFn, IEEE.Binary, ScalarOp
deriving instance DecidableEq for HostView.Operation, Memory.Program, IR.BankOp
deriving instance DecidableEq for AtomicLibrary.Op, Interface.Settlement.Action, ProtocolLibrary.Op, Vive.Std.ProtocolOp
deriving instance DecidableEq for ObjectOp
deriving instance DecidableEq for CallRange, WindowSeries, WindowBorrow

/-- A constructor comparison covers its left input. Returning no decision
    for the right therefore establishes that the operations differ. -/
@[inline] private def compareCase {left : Op} (right : Op)
    (read : (v : Op) → Option (Decidable (left = v)))
    (covered : (read left).isSome) : Decidable (left = right) :=
  match seen : read right with
  | some equality => equality
  | none => isFalse (by intro h; subst right; rw [seen] at covered; contradiction)

section
open Lean
set_option compiler.extract_closed false
local macro_rules
| `(compareFields $left:ident $right:ident) => do
  let motive ← `(fun x => Decidable (x = $right))
  Operand.onFields (motive := some motive) Operation.fieldRoles left fun name fields => do
    let op ← `(.$(mkIdent name):ident ..)
    -- For a matching constructor, injectivity reduces the decision to its fields.
    let injection := mkIdent <| (``Operation ++ name).str "injEq"
    let check ← if fields.isEmpty then `(isTrue rfl)
      else `(decidable_of_iff _ (iff_of_eq ($injection:ident ..)).symm)
    `(compareCase $right:ident (fun | $op:term => some $check:term | _ => none) rfl)
set_option compiler.extract_closed true

instance : DecidableEq Op := fun left right => compareFields left right
end

deriving instance DecidableEq for IR.Instruction
deriving instance DecidableEq for ByteLiteral, ByteSource, IR.Grants, IR.CapabilityFrame
end Vive.Core
