-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Analysis.Tables
import Vive.Core.IR.Object

namespace Vive.Core

/-- Index resolved layouts in order, keeping the last entry for each name. -/
def Record.byName (records : List Record) : Std.HashMap String Record :=
  Analysis.toMap records fun r => (r.name,r)

/-- Traverse representation edges, including instantiated fields of recursive
    stores. Phantom arguments have no representation edge. -/
def Ty.storedTypes (byName : Std.HashMap String Record) (roots : List Ty) : Result (List Ty) :=
  let children : Ty → Result (List Ty)
    | .named n args => return (byName[n]?).toList.flatMap fun r => (r.fieldsAt args).map (·.ty)
    | .array _ e | .arrayPrefix _ e | .destinations e | .destination e | .cell e | .buf e | .slots e | .compact e | .ref e | .slice e | .view _ e => return [e]
    | _ => return []
  Analysis.Reachable.reachableFromRoots roots children

/-- Non-generic C products are validated once at declaration. Generic
    products must also satisfy the representation after substitution. -/
def ObjectShape.instances? (records : List Record) : Option (List Ty → Result (List Ty)) := do
  guard (records.any fun r => r.reprC && !r.params.isEmpty)
  let byName := Record.byName records
  return fun roots => return (← Ty.storedTypes byName roots).filter fun
    | .named n (_ :: _) => (byName[n]?).any (·.reprC)
    | _ => false

def ObjectShape.parameters : ObjectShape → List String
  | .scalar (.var n) => [n]
  | .scalar _ => []
  | .array _ elem => elem.parameters
  | .product _ fields => (fields.flatMap ObjectShape.parameters).eraseDups

end Vive.Core
