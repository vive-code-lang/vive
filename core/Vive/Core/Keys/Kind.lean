-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

namespace Vive.Core.Keys

inductive Kind where
  | hash | foldRef | hashRef | equal | compare | compareRef | equalRef
  deriving BEq, Repr, Hashable

instance : LawfulBEq Kind where
  rfl := by intro x; cases x <;> rfl
  eq_of_beq := by intro x y h; cases x <;> cases y <;> first | rfl | contradiction

def Kind.isBorrowedOp : Kind → Bool
  | .hashRef | .equalRef | .compareRef => true
  | _ => false

def Kind.name : Kind → String
  | .foldRef => "fold_ref"
  | .hashRef => "hash_ref"
  | .equalRef => "equal_ref"
  | .compareRef => "compare_ref"
  | .hash => "hash"
  | .equal => "equal"
  | .compare => "compare"

def integerLeaf (t : Ty) := t matches .word | .integer _ | .octet

/-- A composite key may need a borrowed traversal on the same type.
    Scalar workers contain their entire computation. -/
def Kind.borrowed? (k : Kind) (t : Ty) : Option Kind :=
  if integerLeaf t then none else match k with
  | .hash => some .hashRef
  | .hashRef => some .foldRef
  | .equal => some .equalRef
  | .compare => some .compareRef
  | _ => none

def Kind.ofRef : RefRelation → Kind
  | .compare => .compareRef
  | .equal => .equalRef

end Vive.Core.Keys
