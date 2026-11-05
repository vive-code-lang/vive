import Vive.Core.IR.Program

namespace Vive.Core.Keys

inductive Kind where
  | hash | foldRef | hashRef | equal | compare | compareRef | equalRef
  deriving BEq, Repr

def Kind.name : Kind → String
  | .foldRef => "fold_ref"
  | .hashRef => "hash_ref"
  | .equalRef => "equal_ref"
  | .compareRef => "compare_ref"
  | .hash => "hash"
  | .equal => "equal"
  | .compare => "compare"

/-- Owning operations borrow their operands for the same structural traversal. -/
def Kind.borrowed? : Kind → Option Kind
  | .hash => some .hashRef
  | .equal => some .equalRef
  | .compare => some .compareRef
  | _ => none

def Kind.ofRef : RefRelation → Kind
  | .compare => .compareRef
  | .equal => .equalRef

end Vive.Core.Keys
