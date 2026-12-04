-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Registry
import Vive.Core.CLayout.Types

/-! Match the physical storage recursively to the selected
source type. Array counts and member ordinals are part
of the correspondence. -/
namespace Vive.Core.Native.Resources

open Vive.C.Resources (Shape Shapes Registry)

private def store (kind : C.Resources.Kind) (name : String) (elem : Shape) :=
  Shape.store kind name (decide (elem ≠ .word)) elem

def describe (rs : List Record) (ctype : Ty → String) : Nat → Ty → Option Shape
  | _,.word => some .word
  | _,.owner => some .owner
  | n+1,.array m elem => (describe rs ctype n elem).map (.array m)
  | n+1,.buf elem => (describe rs ctype n elem).map (store .buffer (ctype elem))
  | n+1,.slots elem => (describe rs ctype n elem).map (store .slots (ctype elem))
  | n+1,.compact elem => (describe rs ctype n elem).map (store .compact (ctype elem))
  | n+1,.named name args => do
    let d ← rs.find? (·.name == name)
    guard (!d.isHostOwned && d.params.length == args.length)
    let row := fun (ts : List Ty) => (ts.mapM (describe rs ctype n)).map (Shape.product ∘ Shapes.ofList)
    if d.cases.isEmpty then row ((d.fieldsAt args).map (·.ty)) else
      let cases_ ← (List.range d.cases.length).mapM fun t => row ((d.caseFields args t).map (·.1.ty))
      return .tagged (.ofList cases_)
  | _,_ => none

structure Checked (r : Registry) (records : List Record) (l : Layout) (ty : Ty) where
  shape : Shape
  logical : describe records l.ctype l.types.length ty = some shape
  physical : r.types.fits shape (l.ctype ty)
  destructor : r.plan (l.ctype ty) (l.dropName ty) = some shape.plan

def check (r : Registry) (records : List Record) (l : Layout) (ty : Ty) :
    Option (Checked r records l ty) :=
  match hit : describe records l.ctype l.types.length ty with
  | none => none
  | some t =>
    if h : r.types.fits t (l.ctype ty) ∧ r.plan (l.ctype ty) (l.dropName ty) = some t.plan then
      some ⟨t,hit,h.1,h.2⟩
    else none

end Vive.Core.Native.Resources
