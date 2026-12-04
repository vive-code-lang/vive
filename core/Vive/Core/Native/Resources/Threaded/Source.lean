-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Registry
import Vive.Core.Native.Resources.Source

/-! Resolve recursive types from the physical entry wrappers.
Each internal descent names the type of its selected source field. -/
namespace Vive.Core.Native.Resources.Threaded

open C.Resources (Registry Shape)
open C.Resources.Threaded (Program Stage System)

def index (r : Registry) (layout : Layout) (ty : Ty) : Option Nat := do
  let (f,_) ← r.find? (layout.dropName ty)
  let [.walk name loc base] := f.body | none
  guard (f.pointee = layout.ctype ty ∧ f.parameter = base ∧ r.active name loc)
  return loc

def root (r : Registry) (rs : List Record) (layout : Layout) (ty : Ty) :=
  describeWith rs layout.ctype (index r layout) layout.types.length ty

private def field (r : Registry) (rs : List Record) (layout : Layout) (sys : System) (caller : Stage)
    (position : Nat) (ty : Ty) : Option Shape := do
  if let some edge := caller.loop.sites.find? (·.field == position) then
    guard (index r layout ty = some edge.target)
    return .link (sys.stages.length + edge.pc) (layout.ctype ty)
  root r rs layout ty

private def payload (ty : Ty) : Option (C.Resources.Kind × Ty) :=
  match ty with
  | .slots elem => some (.slots,elem)
  | .buf elem => some (.buffer,elem)
  | _ => none

/-- A walk entry corresponds to a unique typed store. The payload fields
    retain their source aliases, while each cyclic field resolves to its
    own typed return site in the same C program. -/
def entry (r : Registry) (rs : List Record) (layout : Layout) (sys : System) (stage : Stage) (id : Nat) :
    Option (Ty × Shape) := do
  let [t] := layout.types.filter (fun ty => index r layout ty == some id) | none
  let (kind,elem) ← payload t
  let .named name args := elem | none
  let form ← record rs name args (field r rs layout sys stage)
  let value := Shape.store kind (layout.ctype elem) true form
  guard (r.types.fits value (layout.ctype t))
  return (t,value)

def entries (r : Registry) (rs : List Record) (layout : Layout) (sys : System) :=
  sys.stages.zipIdx.mapM fun (stage,i) => entry r rs layout sys stage i

end Vive.Core.Native.Resources.Threaded
