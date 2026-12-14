-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Hidden

/-! The fields produced by a percent reference have exactly their
    declaration's type, selected occupancy and nominal identity.
    Their source order determines their physical ordinals. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame Use)
open Vive.Frontend.Layouts (physical hiddenName withSlots inputGroup entryField)
open Vive.Source (Field Formal)

abbrev binding (ns : Option String) (f : Frame) := (physical ns f).get

theorem binding_eq (ns : Option String) (f : Frame) (n : String) :
    binding ns f n = if ns.any (f.hides · n) then hiddenName f.key n else n := by
  cases ns with
  | none => rfl
  | some file =>
    by_cases own : f.origin = file <;> simp [binding,physical,Vive.Analysis.withMembers,Frame.hides,own]

def occupancy (u : Use) (x : Vive.SourceSlots.Field) :=
  (selectedNames u).contains x.name && x.type.isSome

theorem active_eq (mem : x ∈ (u : Use).frame.fields) : u.active x = occupancy u x :=
  Bool.eq_iff_iff.mpr (by simpa [occupancy,Option.isSome_iff_ne_none] using active_iff mem)

def formal (ns : Option String) (u : Use) (x : Vive.SourceSlots.Field) (i : Nat) : Formal := {
  name := binding ns u.frame x.name
  type := x.type
  live := occupancy u x
  brand := some ⟨u.frame.name,i,u.frame.origin⟩ }

def fields (ns : Option String) (u : Use) := u.frame.fields.zipIdx.map fun (v,i) => Field.slot (formal ns u v i)

@[simp] theorem bind_slots (ns : Option String) (u : Use)
    (read : (String → String) → (Vive.SourceSlots.Field → Bool) → α) :
    withSlots ns u read = read (binding ns u.frame) u.active := rfl

theorem actual (ns : Option String) (u : Use) : inputGroup ns u = fields ns u := by
  rw [inputGroup,bind_slots,List.mapIdx_eq_zipIdx_map]
  apply List.map_congr_left
  rintro ⟨x,i⟩ pair
  have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp pair)
  simp [formal,active_eq mem]

theorem selected (schemas : Collection ms fs) (src : Chosen fs word u) :
    entryField fs ns (.group word) = .ok (some u.frame,fields ns u) := by
  have sign : word.startsWith "%" := marked_iff.mpr src.marker
  simp [entryField, Text.isPrefixOf_eq,sign,(resolve_iff schemas sign).mpr src,actual,pure,Except.pure,bind,Except.bind]

theorem at_index {i : Nat} : (fields ns u)[i]? = some out ↔
    ∃ x, u.frame.fields[i]? = some x ∧ out = .slot (formal ns u x i) := by
  simp only [fields,List.getElem?_map,List.getElem?_zipIdx]
  cases u.frame.fields[i]? <;> simp [eq_comm]

theorem stored {i : Nat} (schemas : Collection ms fs) (ref : Chosen fs word u) (pos : u.frame.fields[i]? = some x) :
    ∃ args : List Field, entryField fs ns (.group word) = .ok (some u.frame,args) ∧ args.length = u.frame.fields.length ∧
      args[i]? = some (Field.slot (formal ns u x i)) :=
  ⟨_,selected schemas ref,by simp [fields],at_index.mpr ⟨_,pos,rfl⟩⟩

end ViveProofs.CoreSyntax.Schemas.Groups

