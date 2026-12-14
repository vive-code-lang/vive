-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Registry
import Vive.Core.CLayout.Types
import Vive.Core.IR.CaseFields

/-! Match the physical storage recursively to the selected
source type. Array counts and member ordinals are part
of the correspondence. -/
namespace Vive.Core.Native.Resources

open Vive.C.Resources (Shape Shapes Registry)

private def visits : Shape → Bool
  | .word | .atom _ => false
  | _ => true

private def store (kind : C.Resources.Kind) (name : String) (elem : Shape) :=
  Shape.store kind name (visits elem) elem

private def leaf (ctype : Ty → String) (ty : Ty) : Option Shape :=
  match ty with
  | .word => some .word
  | .owner => some .owner
  | .boolean | .octet | .integer _ | .fp _ | .span | .bytes | .mutbytes | .packedBytes .. | .view .. | .ref _ | .slice _ =>
    some (.atom (ctype ty))
  | _ => none

def record (rs : List Record) (l : Layout) (name : String) (args : List Ty) (get : Nat → Ty → Option Shape) : Option Shape := do
  let d ← rs.find? (·.name == name)
  guard (!d.isHostOwned && d.params.length == args.length)
  let row := fun (fields : List (Field × Nat)) =>
    (fields.mapM (fun (member : Field × Nat) => get member.2 member.1.ty)).map (Shape.product ∘ Shapes.ofList)
  if let some (tag,key) := l.nullable[Ty.named name args]? then
    guard (d.cases.length = 2 ∧ tag < 2 ∧ (d.caseFields args (1-tag)).isEmpty)
    let path ← C.Resources.Path.pointer key
    let .product contents ← row (d.caseFields args tag) | none
    return .nullable path tag contents
  if d.cases.isEmpty then row (d.fieldsAt args).zipIdx else
    let arms ← (d.casesAt args).mapM fun (_,fields) => row fields
    return .tagged (.ofList arms)

private def component (rs : List Record) (l : Layout) (next : Ty → Option Shape) : Ty → Option Shape
  | .array n elem => (next elem).map (.array n)
  | .arrayPrefix n elem => (next elem).map (.arrayPrefix n)
  | .cell elem => (next elem).map fun s => .cell (l.ctype elem) (visits s) s
  | .buf elem => (next elem).map (store .buffer (l.ctype elem))
  | .slots elem => (next elem).map (store .slots (l.ctype elem))
  | .compact elem => (next elem).map (store .compact (l.ctype elem))
  | .named name args => record rs l name args (fun _ => next)
  | t => leaf l.ctype t

def describeWith (rs : List Record) (l : Layout) (links : Ty → Option Nat) : Nat → Ty → Option Shape
  | 0,t => leaf l.ctype t
  | n+1,t =>
    if let some id := links t then some (.link id (l.ctype t))
    else component rs l (describeWith rs l links n) t

def describe (rs : List Record) (l : Layout) := describeWith rs l (fun _ => none)

abbrev Resolver := Registry → String → String → Option Vive.C.Resources.Plan

structure Checked (r : Registry) (records : List Record) (l : Layout) (ty : Ty) (resolve : Resolver := Registry.plan) where
  shape : Shape
  logical : describe records l l.types.length ty = some shape
  physical : r.types.fits shape (l.ctype ty)
  destructor : resolve r (l.ctype ty) (l.dropName ty) = some shape.plan

def checkWith (resolve : Resolver) (r : Registry) (records : List Record) (l : Layout) (ty : Ty) :
    Option (Checked r records l ty resolve) :=
  match hit : describe records l l.types.length ty with
  | none => none
  | some t =>
    if h : r.types.fits t (l.ctype ty) ∧ resolve r (l.ctype ty) (l.dropName ty) = some t.plan then
      some ⟨t,hit,h.1,h.2⟩
    else none

def check := checkWith Registry.plan

end Vive.Core.Native.Resources
