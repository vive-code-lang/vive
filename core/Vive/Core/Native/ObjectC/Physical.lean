-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Selection
import Vive.C.Objects.Headers

namespace Vive.Core.Native.ObjectC
namespace ABI
open C.Objects (Storage)
open C.Objects.Declarations (Declaration Registry lookup)
abbrev Field := C.Objects.Declarations.Field
deriving instance DecidableEq for C.Objects.Declarations.Declaration

/-- An actual C typedef and its layout assertions, recursively
    linked to a logical shape. Scalars are the native representation
    selected by the type, including the unsigned IEEE bit carriers. -/
inductive Physical (reg : Registry) : String → ObjectShape → Prop where
  | scalar (native : Storage.named name = some k) (kind : stage (.scalar t) = some k) :
      Physical reg name (.scalar t)
  | array (composite : Storage.named name = none)
      (decl : lookup reg name = some ⟨name,.array ty n,(ObjectShape.array n elem).layout⟩)
      (child : Physical reg ty elem) : Physical reg name (.array n elem)
  | record {fs : List ObjectShape} {members : List Field} (composite : Storage.named name = none)
      (decl : lookup reg name = some ⟨name,.record a members,(ObjectShape.product a fs).layout⟩)
      (length : fs.length = members.length)
      (child : ∀ x ∈ fs.attach.zip members, Physical reg x.2.type_ x.1.val) :
      Physical reg name (.product a fs)

private def examine {P : α → Prop} (select : (x : α) → Option (PLift (P x))) :
    (xs : List α) → Option (PLift (∀ x ∈ xs, P x))
  | [] => some ⟨by simp⟩
  | x :: xs => do
    let first ← select x
    let more ← examine select xs
    return ⟨by
      intro u h
      rcases List.mem_cons.mp h with rfl | h
      · exact first.down
      · exact more.down _ h⟩

def physical (reg : Registry) (name : String) : (s : ObjectShape) → Option (PLift (Physical reg name s))
  | .scalar t => do
    match h : Storage.named name with
    | some k =>
      if source : stage (.scalar t) = some k then return ⟨.scalar h source⟩
      else none
    | none => none
  | .array n elem => do
    let ⟨_,.array ty _,_⟩ ← lookup reg name | none
    if composite : Storage.named name = none then
      if decl : lookup reg name = some ⟨name,.array ty n,(ObjectShape.array n elem).layout⟩ then
        return ⟨.array composite decl (← physical reg ty elem).down⟩
      else none
    else none
  | .product a fs => do
    let ⟨_,.record _ fields,_⟩ ← lookup reg name | none
    if composite : Storage.named name = none then
      if decl : lookup reg name = some ⟨name,.record a fields,(ObjectShape.product a fs).layout⟩ then
        if length : fs.length = fields.length then
          let items ← examine (fun (x : {u // u ∈ fs} × Field) => physical reg x.2.type_ x.1.val) (fs.attach.zip fields)
          return ⟨.record composite decl length items.down⟩
        else none
      else none
    else none
termination_by s => sizeOf s
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem x.1.property
    simp; omega

def geometry (reg : Registry) (name : String) : Option ObjectShape.Layout :=
  match Storage.named name with
  | some storage => some ⟨storage.width,storage.width,[]⟩
  | none => (lookup reg name).map Declaration.geometry

private theorem scalar_geometry {t : Ty} (h : stage (.scalar t) = some k) :
    (ObjectShape.scalar t).layout = ⟨k.width,k.width,[]⟩ := by
  cases t <;> try contradiction
  case fp p => cases p <;> cases h <;> rw [ObjectShape.layout] <;> rfl
  all_goals cases h; rw [ObjectShape.layout.eq_def]; rfl

theorem Physical.geometry (h : Physical reg name s) : ABI.geometry reg name = some s.layout := by
  cases h with
  | scalar decl same => simp [ABI.geometry,decl,scalar_geometry same]
  | array ty decl _ | record ty decl _ _ => simp [ABI.geometry,ty,decl]

theorem Physical.header (h : Physical reg name s) (many : Reference.ObjectCodec.composite s) :
    ∃ d, lookup reg name = some d ∧ d.name = name ∧ d.geometry = s.layout := by
  cases h with
  | scalar => contradiction
  | array _ decl _ | record _ decl _ _ => exact ⟨_,decl,rfl,rfl⟩

end ABI

end Vive.Core.Native.ObjectC
