-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Registry
import Vive.Core.CLayout.Types

/-! Match the physical storage recursively to the selected
source type. Array counts and member ordinals are part
of the correspondence. -/
namespace Vive.Core.Native.Resources

open Vive.C.Resources (Shape Shapes Registry)

private def store (kind : C.Resources.Kind) (name : String) (elem : Shape) :=
  let visited := match elem with | .word | .atom _ => false | _ => true
  Shape.store kind name visited elem

private def leaf (ctype : Ty → String) (ty : Ty) : Option Shape :=
  match ty with
  | .word => some .word
  | .owner => some .owner
  | .boolean | .octet | .integer _ | .fp _ | .span | .bytes | .mutbytes | .view .. | .ref _ | .slice _ =>
    some (.atom (ctype ty))
  | _ => none

def record (rs : List Record) (name : String) (args : List Ty) (get : Nat → Ty → Option Shape) : Option Shape := do
  let d ← rs.find? (·.name == name)
  guard (!d.isHostOwned && d.params.length == args.length)
  let row := fun (fields : List (Field × Nat)) =>
    (fields.mapM (fun (member : Field × Nat) => get member.2 member.1.ty)).map (Shape.product ∘ Shapes.ofList)
  if d.cases.isEmpty then row (d.fieldsAt args).zipIdx else
    let arms ← (List.range d.cases.length).mapM fun tag => row (d.caseFields args tag)
    return .tagged (.ofList arms)

private def component (rs : List Record) (ctype : Ty → String) (next : Ty → Option Shape) : Ty → Option Shape
  | .array n elem => (next elem).map (.array n)
  | .buf elem => (next elem).map (store .buffer (ctype elem))
  | .slots elem => (next elem).map (store .slots (ctype elem))
  | .compact elem => (next elem).map (store .compact (ctype elem))
  | .named name args => record rs name args (fun _ => next)
  | t => leaf ctype t

def describeWith (rs : List Record) (ctype : Ty → String) (links : Ty → Option Nat) : Nat → Ty → Option Shape
  | 0,t => leaf ctype t
  | n+1,t =>
    if let some id := links t then some (.link id (ctype t))
    else component rs ctype (describeWith rs ctype links n) t

def describe (rs : List Record) (ctype : Ty → String) := describeWith rs ctype (fun _ => none)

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
