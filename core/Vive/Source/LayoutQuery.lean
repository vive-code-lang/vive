-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Source

/-- The two compile-time properties of a value's inline representation. -/
inductive LayoutQuery where
  | size | align
  deriving BEq, DecidableEq, Repr, Inhabited

namespace LayoutQuery

def op : LayoutQuery → String
  | .size => "type.size"
  | .align => "type.align"

def fromOp? : String → Option LayoutQuery
  | "type.size" => some .size
  | "type.align" => some .align
  | _ => none

theorem fromOp?_iff : fromOp? key = some q ↔ key = q.op := by
  constructor
  · intro read
    unfold fromOp? at read
    split at read <;> cases read <;> rfl
  · rintro rfl
    cases q <;> rfl

def fromCall? : String → Option LayoutQuery
  | "sizeof" => some .size
  | "alignof" => some .align
  | _ => none

def typeOperand (op : String) (index : Nat) := index == 2 && (fromOp? op).isSome

end LayoutQuery
end Vive.Source
