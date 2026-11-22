-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.IR.Object

namespace Vive.Core

/-- Traverse representation edges, including instantiated fields of recursive
    stores. Phantom arguments have no representation edge. -/
def Ty.storedTypes (records : List Record) : List Ty → Result (List Ty) :=
  let byName := Std.HashMap.ofList (records.map fun r => (r.name, r))
  let children : Ty → Result (List Ty)
    | .named n args => return (byName[n]?).toList.flatMap fun r => (r.fieldsAt args).map (·.ty)
    | .array _ e | .buf e | .slots e | .compact e | .ref e | .slice e | .view _ e => return [e]
    | _ => return []
  fun roots => Analysis.Reachable.reachableFromRoots roots children

/-- Non-generic C products are validated once at declaration. Generic
    products must also satisfy the representation after substitution. -/
def ObjectShape.instances (records : List Record) : List Ty → Result (List Ty) :=
  let names := (records.filter fun r => r.reprC && !r.params.isEmpty).map (·.name)
  if names.isEmpty then fun _ => pure [] else
  let products := Std.HashSet.ofList names
  let types := Ty.storedTypes records
  fun roots => return (← types roots).filter fun
    | .named n _ => products.contains n
    | _ => false

partial def ObjectShape.parameters : ObjectShape → List String
  | .scalar (.var n) => [n]
  | .scalar _ => []
  | .array _ elem => elem.parameters
  | .product _ fields => (fields.flatMap ObjectShape.parameters).eraseDups

end Vive.Core
