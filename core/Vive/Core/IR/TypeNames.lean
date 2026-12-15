-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.TypeTraversal

namespace Vive.Core.Ty

/-- Present a type in the selected scope, including names inside type arguments. -/
def mapNames (name : String → String) (t : Ty) : Ty :=
  match t with
  | .named n ts => .named (name n) (ts.map (mapNames name))
  | .host (.record n) => .host (.record (name n))
  | .host (.slice (.record n)) => .host (.slice (.record (name n)))
  | .packedBytes w (.packet n) => .packedBytes w (.packet ((PackedName.ofDeclaration? (name n)).getD n))
  | .integer (.fixed n r) => .integer (.fixed (name n) r)
  | .integer (.interval n lo hi) => .integer (.interval (name n) lo hi)
  | other => match _h : other.inner? with
    | some x => other.withInner (mapNames name x)
    | none => other
termination_by sizeOf t
decreasing_by
  · decreasing_tactic
  · exact inner_lt _h

end Vive.Core.Ty
