-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Registry
import Vive.Core.IR.Declarations

/-! Match the physical storage recursively to the selected
source type. Array counts and member ordinals are part
of the correspondence. -/
namespace Vive.Core.Native.Resources

open Vive.C.Resources (Shape Shapes Registry)

def members (records : List Record) (name : String) (args : List Ty) : Option (List Ty) := do
  let d ← records.find? (·.name == name)
  guard (d.cases.isEmpty && !d.isHostOwned && d.params.length == args.length)
  return (d.fieldsAt args).map (·.ty)

mutual
def declared (records : List Record) : Shape → Ty → Bool
  | .word,.word | .owner,.owner => true
  | .array n t,.array m elem => n == m && declared records t elem
  | .product fs,.named name args => (members records name args).any (declaredFields records fs)
  | _,_ => false

def declaredFields (records : List Record) : Shapes → List Ty → Bool
  | .nil,[] => true
  | .cons t ts,x :: xs => declared records t x && declaredFields records ts xs
  | _,_ => false
end

structure Checked (r : Registry) (records : List Record) (ty : Ty) (alias fn : String) where
  shape : Shape
  physical : r.types.shape alias = some shape
  logical : declared records shape ty
  destructor : r.plan alias fn = some shape.plan

def check (r : Registry) (records : List Record) (ty : Ty) (alias fn : String) :
    Option (Checked r records ty alias fn) :=
  match hit : r.types.shape alias with
  | none => none
  | some t =>
    if h : declared records t ty ∧ r.plan alias fn = some t.plan then some ⟨t,hit,h.1,h.2⟩ else none

end Vive.Core.Native.Resources
