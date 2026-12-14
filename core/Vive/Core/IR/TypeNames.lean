-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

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
  | .view w x => .view w (mapNames name x)
  | .array n x => .array n (mapNames name x)
  | .arrayPrefix n x => .arrayPrefix n (mapNames name x)
  | .destinations x => .destinations (mapNames name x)
  | .destination x => .destination (mapNames name x)
  | .cell x => .cell (mapNames name x)
  | .buf x => .buf (mapNames name x)
  | .slots x => .slots (mapNames name x)
  | .compact x => .compact (mapNames name x)
  | .ref x => .ref (mapNames name x)
  | .slice x => .slice (mapNames name x)
  | other => other

end Vive.Core.Ty
