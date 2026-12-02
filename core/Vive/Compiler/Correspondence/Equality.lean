-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

namespace Vive.Core

deriving instance DecidableEq for IR.LaneOp, IR.LaneWidth, IR.Bin
deriving instance DecidableEq for ByteLayout, PlacePath, RefRelation, WordTable
deriving instance DecidableEq for IntFn, IntOp, IEEE.Binary, ScalarOp
deriving instance DecidableEq for HostView.Operation, Memory.Program, IR.BankOp
deriving instance DecidableEq for AtomicLibrary.Op, Interface.Settlement.Action, ProtocolLibrary.Op, Vive.Std.ProtocolOp
namespace ObjectShape

mutual
  private def eqShape : ObjectShape → ObjectShape → Bool
    | .scalar a, .scalar b => a == b
    | .array i a, .array j b => i == j && eqShape a b
    | .product i a, .product j b => i == j && eqFields a b
    | _, _ => false
  private def eqFields : List ObjectShape → List ObjectShape → Bool
    | [], [] => true
    | x::xs, y::ys => eqShape x y && eqFields xs ys
    | _, _ => false
end

private theorem eqShape_iff (a b : ObjectShape) : eqShape a b = true ↔ a = b := by
  induction a using ObjectShape.rec (motive_2 := fun xs => ∀ ys, eqFields xs ys = true ↔ xs = ys) generalizing b
  case nil ys => cases ys <;> simp [eqFields]
  case cons _ _ _ _ ys => cases ys <;> simp_all [eqFields]
  all_goals cases b <;> simp_all [eqShape]

instance : DecidableEq ObjectShape := fun a b => decidable_of_iff (eqShape a b) (eqShape_iff a b)

end ObjectShape
deriving instance DecidableEq for ObjectShape.Layout, ObjectOp
deriving instance DecidableEq for CallRange, WindowSeries, WindowBorrow
set_option maxHeartbeats 0 in
deriving instance DecidableEq for Operation, IR.Instruction
deriving instance DecidableEq for ByteLiteral, ByteSource, IR.Grants, IR.CapabilityFrame
end Vive.Core
