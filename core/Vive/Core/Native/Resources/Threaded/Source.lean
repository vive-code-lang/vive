-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.C.Resources.Threaded.Registry
import Vive.Core.Native.Resources.Source

/-! Resolve recursive types from the physical entry wrappers.
Each internal descent names the type of its selected source field. -/
namespace Vive.Core.Native.Resources.Threaded

open C.Resources (Path Registry Shape)
open C.Resources.Threaded (Program Site Stage System)

def index (r : Registry) (layout : Layout) (ty : Ty) : Option Nat := do
  let (f,_) ← r.find? (layout.dropName ty)
  let [.walk name loc base] := f.body | none
  guard (f.pointee = layout.ctype ty ∧ f.parameter = base ∧ r.active name loc)
  return loc

def root (r : Registry) (rs : List Record) (layout : Layout) (ty : Ty) :=
  describeWith rs layout (index r layout) layout.types.length ty

private def atMember (r : Registry) (rs : List Record) (layout : Layout) (sys : System) (sites : Std.HashMap Path Site) :
    Nat → Path → Ty → Option Shape
  | 0,_,_ => none
  | fuel+1,path,ty => do
    if let some edge := sites[path]? then
      guard (index r layout ty = some edge.target)
      return .link (sys.stages.length + edge.pc) (layout.ctype ty)
    let step := atMember r rs layout sys sites fuel
    match ty with
    | .named name args => record rs layout name args (fun n => step (path ++ [.field n]))
    | .array n elem => do
      let plain ← root r rs layout ty
      if plain.plan = .done then return plain
      let cells ← (List.range n).mapM fun j => step (path ++ [.item j]) elem
      return .fixed (.ofList cells)
    | _ => root r rs layout ty

private def payload (l : Layout) (ty : Ty) : Option (Ty × (Shape → Shape)) :=
  match ty with
  | .slots elem => some (elem,Shape.store .slots (l.ctype elem) true)
  | .buf elem => some (elem,Shape.store .buffer (l.ctype elem) true)
  | .cell elem => some (elem,Shape.cell (l.ctype elem) true)
  | _ => none

/-- A walk entry corresponds to a unique typed store. The payload fields
    retain their source aliases, while each cyclic field resolves to its
    own typed return site in the same C program. -/
def entries (r : Registry) (rs : List Record) (layout : Layout) (sys : System) :=
  let slots := layout.types.groupByKey (index r layout)
  sys.stages.mapIdxM fun i stage => do
    let [t] := slots.getD (some i) [] | none
    let (elem,body) ← payload layout t
    guard (stage.loop.mode.cType = layout.ctype t)
    let decl ← root r rs layout elem
    guard (r.types.fits (body decl) (layout.ctype t))
    let sites := Analysis.Associations.indexBy Site.path id stage.loop.sites
    let inner ← atMember r rs layout sys sites (layout.types.length+1) [] elem
    return (t,body inner)

end Vive.Core.Native.Resources.Threaded
