import Vive.Values.IR.Program

namespace Vive.Values.Keys

inductive Kind where
  | fold | hash | foldRef | hashRef | equal | compare | compareRef | equalRef
  deriving BEq, Repr

def Kind.ofRef : RefRelation → Kind
  | .compare => .compareRef
  | .equal => .equalRef

end Vive.Values.Keys
