-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Hidden
import ViveProofs.CoreSyntax.Frame.Mask

/-! The fields produced by a percent reference have exactly their
    declaration's type, selected occupancy and nominal identity.
    Their source order determines their physical ordinals. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Use)
open Vive.Frontend.Layouts (MemberNames member memberType entryField)
open Vive.Source (Field Formal)

def binding (ns : MemberNames) (name : String) := (ns.lookup name).getD name

def occupancy (u : Use) (x : Vive.SourceSlots.Field) :=
  (selectedNames u).contains x.name && x.kind != .vacant

theorem active_eq (mem : x ∈ (u : Use).frame.fields) : u.active x = occupancy u x :=
  Bool.eq_iff_iff.mpr (by simpa [occupancy] using active_iff mem)

theorem typed (k : Vive.System.Kind) : memberType k = if k = .vacant then none else some (kind k) := by cases k <;> rfl

def formal (ns : MemberNames) (u : Use) (x : Vive.SourceSlots.Field) (i : Nat) : Formal := {
  name := binding ns x.name
  type := if x.kind = .vacant then none else some (kind x.kind)
  live := occupancy u x
  brand := some ⟨u.frame.name,i,u.frame.origin⟩ }

def fields (ns : MemberNames) (u : Use) := u.frame.fields.zipIdx.map fun (v,i) => Field.slot (formal ns u v i)

theorem actual (ns : MemberNames) (u : Use) :
    u.frame.fields.zipIdx.map (fun (x,i) => Field.slot (member ns u x i)) = fields ns u := by
  apply List.map_congr_left
  rintro ⟨x,i⟩ pair
  have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp pair)
  simp [member,formal,binding,MemberNames.physical,active_eq mem,typed]

theorem selected (schemas : Collection ms fs) (src : Chosen fs word u) :
    entryField fs ns (.group word) = .ok (fields ns u) := by
  have sign : word.startsWith "%" := marked_iff.mpr src.marker
  simp [entryField, Text.isPrefixOf_eq,sign,(resolve_iff schemas sign).mpr src,actual,pure,Except.pure,bind,Except.bind]

theorem at_index {i : Nat} : (fields ns u)[i]? = some out ↔
    ∃ x, u.frame.fields[i]? = some x ∧ out = .slot (formal ns u x i) := by
  simp only [fields,List.getElem?_map,List.getElem?_zipIdx]
  cases u.frame.fields[i]? <;> simp [eq_comm]

theorem stored {i : Nat} (schemas : Collection ms fs) (ref : Chosen fs word u) (pos : u.frame.fields[i]? = some x) :
    ∃ args : List Field, entryField fs ns (.group word) = .ok args ∧ args.length = u.frame.fields.length ∧
      args[i]? = some (Field.slot (formal ns u x i)) :=
  ⟨_,selected schemas ref,by simp [fields],at_index.mpr ⟨_,pos,rfl⟩⟩

end ViveProofs.CoreSyntax.Schemas.Groups

