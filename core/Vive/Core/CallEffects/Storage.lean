-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.IR.TypeTraversal

/-! Native providers affect allocations and disposal through nominal
    storage, fields, type arguments and enclosing containers. -/
namespace Vive.Core.CallPolicy.Storage

/-- Inspect the type spelling for an opaque host or an affected nominal. -/
@[inline] def uses (provider : String → Bool) (t : Ty) : Bool :=
  t.anyTerm fun
    | .host .. => true
    | .named n _ => provider n
    | _ => false

def collect (caller : String) (edges : List (String × String)) (t : Ty) :=
  t.foldNamed (fun es n _ => (caller,n) :: es) edges

def provided (r : Record) :=
  r.isHostOwned || r.isHostView || r.allocator.isSome || r.disposer.isSome || !r.vtable.isEmpty ||
    r.fields.any (fun f => uses (fun _ => false) f.ty)

def seeds (records : List Record) :=
  records.filterMap fun r => if provided r then some r.name else none

def edges (records : List Record) :=
  records.foldl (fun acc r =>
    r.fields.foldl (fun es f => collect r.name es f.ty) acc) []

/-- The same nominal set governs slots and those arguments which reach
    slots. The parameter graph is needed only for a native-bearing tuple. -/
structure Index where
  providers : Std.HashSet String := {}
  inputs : String → List Ty → List Ty := fun _ _ => []
  /-- Names which may select a stored native constant inside a generic call. -/
  pending : Thunk (Std.HashSet String) := Thunk.pure {}

def Index.arguments (s : Index) (name : String) (types : List Ty) : List Ty :=
  if !types.isEmpty && (types.any (uses s.providers.contains) || s.pending.get.contains name)
  then s.inputs name types else []

def Index.external (s : Index) (name : String) (types : List Ty) : Bool :=
  (s.arguments name types).any (uses s.providers.contains)

end Vive.Core.CallPolicy.Storage
