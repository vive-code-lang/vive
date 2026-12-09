-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! Native providers affect allocations and disposal through nominal
    storage, fields, type arguments and enclosing containers. -/
namespace Vive.Core.CallPolicy.Storage

/-- Inspect the type spelling for an opaque host or an affected nominal. -/
def uses (provider : String → Bool) : Ty → Bool
  | .host .. => true
  | .named n ts => provider n || ts.attach.any (fun t => uses provider t.val)
  | .view _ t | .array _ t | .arrayPrefix _ t | .destinations t | .destination t | .cell t
  | .buf t | .slots t | .compact t | .ref t | .slice t => uses provider t
  | _ => false
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem t.property; omega)

def collect (caller : String) (edges : List (String × String)) : Ty → List (String × String)
  | .named n ts => ts.foldl (fun acc t => collect caller acc t) ((caller,n) :: edges)
  | .view _ t | .array _ t | .arrayPrefix _ t | .destinations t | .destination t | .cell t
  | .buf t | .slots t | .compact t | .ref t | .slice t => collect caller edges t
  | _ => edges
termination_by t => sizeOf t

def provided (r : Record) :=
  r.isHostOwned || r.isHostView || r.allocator.isSome || r.disposer.isSome || !r.vtable.isEmpty ||
    r.fields.any (fun f => uses (fun _ => false) f.ty)

def seeds (records : List Record) :=
  records.filterMap fun r => if provided r then some r.name else none

def edges (records : List Record) :=
  records.foldl (fun acc r =>
    r.fields.foldl (fun es f => collect r.name es f.ty) acc) []

end Vive.Core.CallPolicy.Storage
