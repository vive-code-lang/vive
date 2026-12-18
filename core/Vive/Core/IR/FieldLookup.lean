-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Record

namespace Vive.Core

/-- Build the result outside the loop so the search can borrow every list cell. -/
@[noinline, reducible] private def Field.atIndex (f : Field) (i : Nat) := some (i,f.ty)

/-- Field names and ordinals survive specialization. Substitute only the
    selected type, without constructing the instantiated layout. -/
def Record.fieldType? (r : Record) (args : List Ty) (name : String) : Option (Nat × Ty) :=
  let hit := locate name 0 r.fields
  if args.isEmpty then hit else hit.map fun (i,t) => (i,t.subst (r.params.zip args))
where
  locate (name : String) (offset : Nat) : List Field → Option (Nat × Ty)
    | [] => none
    | f :: fs => if f.name == name then f.atIndex offset else locate name (offset+1) fs

end Vive.Core
