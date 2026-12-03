-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks

namespace Vive.C.Objects.Locals
open Machine (Code)
open Scalar (Place)

structure Source where
  slot : Nat
  indirect : Bool
  offset : Nat
  ty : String
  deriving DecidableEq, Repr

def home (c : Code) (p : Place) : Option (Nat × Variable) := do
  let i ← Machine.index c.worker.vars p
  return (i,← c.worker.vars[i]?)

def object (c : Code) (p : Place) : Option Source := do
  let (slot,v) ← home c p
  return ⟨slot,false,0,v.ty⟩

def point (c : Code) (p : Place) : Option Source := do
  let (slot,v) ← home c p
  return ⟨slot,true,0,← c.references.lookup v.ty⟩

/-- Follow the actual member name in the active declaration and
    accumulate its offset in the enclosing object. -/
def field (c : Code) (parent : Source) (key : String) : Option Source := do
  let record ← Declarations.lookup c.registry parent.ty
  let .record _ fs := record.form | none
  let (member,i) ← fs.zipIdx.find? fun (f,i) => (key == "f" ++ toString i) || key == f.alias
  let offset ← record.geometry.offsets[i]?
  return {parent with offset := parent.offset + offset,ty := member.type_}

def source (c : Code) : Place → Option Source
  | .name id => object c (.name id)
  | .deref p => object c (.deref p) <|> point c p
  | .field p key => (source c p).bind (field c · key)

def put (c : Code) (p : Place) (ty : String) (borrow_ : Bool) : Option Nat := do
  let (i,v) ← home c p
  guard (!v.constant && (if borrow_ then c.references.lookup v.ty == some ty else v.ty == ty))
  return i

def measure (c : Code) (t : String) := (Objects.layout c.registry t).map (·.size)

end Vive.C.Objects.Locals
