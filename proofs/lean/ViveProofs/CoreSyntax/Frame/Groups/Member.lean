-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Hidden
import ViveProofs.CoreSyntax.Frame.Mask

/-! The fields produced by a percent reference have exactly their
    declaration's type, selected occupancy and nominal identity.
    Their source order determines their physical ordinals. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame Use spell entryPart)
open Vive.Frontend.Layouts (MemberNames member memberType entryField)
open Vive.Source (Field Formal)
open Vive.FrameCalls (Slot)

def binding (ns : MemberNames) (name : String) := (ns.lookup name).getD name

def occupancy (u : Use) (x : Vive.SourceSlots.Field) := u.live.contains x.name && x.kind != .vacant

theorem occupancy_iff : occupancy u x ↔ Active u x := by simp [occupancy,Active]

theorem typed (k : Vive.System.Kind) : memberType k = if k = .vacant then none else some (kind k) := by cases k <;> rfl

def formal (ns : MemberNames) (u : Use) (x : Vive.SourceSlots.Field) (i : Nat) : Formal := {
  name := binding ns x.name
  type := if x.kind = .vacant then none else some (kind x.kind)
  live := occupancy u x
  brand := some ⟨u.frame.name,i,u.frame.origin⟩ }

private theorem bit (name_ : Header.Name (x : Vive.SourceSlots.Field).name) :
    (spell u x).contains ':' = occupancy u x :=
  Bool.eq_iff_iff.mpr ((live_iff name_).trans occupancy_iff.symm)

theorem actual (schemas : Collection ms fs) (original : (u : Use).frame ∈ fs) (loc : u.frame.fields[i]? = some x) :
    member fs ns (slotAt u.frame i x) (spell u x) = .ok (.slot (formal ns u x i)) := by
  have match_ := (find_frame schemas).mpr ⟨original,rfl⟩
  have ok := (schemas.ready original).fields x (List.mem_of_getElem? loc)
  simp [member,slotAt,match_,loc,formal,binding,typed,bit ok,pure,Except.pure]

def fields (ns : MemberNames) (u : Use) := u.frame.fields.zipIdx.map fun (v,i) => Field.slot (formal ns u v i)

private theorem zipped (u : Use) :
    u.entry.slots.zip u.entry.tokens =
      u.frame.fields.zipIdx.map fun (v,i) => (slotAt u.frame i v,spell u v) := by
  have reify : u.entry.tokens = u.frame.fields.zipIdx.map (fun pair => spell u pair.1) := by
    rw [show (fun pair : Vive.SourceSlots.Field × Nat => spell u pair.1) = spell u ∘ Prod.fst from rfl,
      ←List.map_map,List.zipIdx_map_fst]
    rfl
  rw [reify]
  unfold Use.entry
  simp only [List.zip,List.zipWith_map,List.zipWith_self]
  rfl

private theorem all {f : γ → Except String β} {key : α → γ} {g : α → β} {xs : List α}
    (ok : ∀ x ∈ xs, f (key x) = .ok (g x)) :
    (xs.map key).mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [List.forall_mem_cons] at ok
    simp [List.mapM_cons,ok.1,ih ok.2,bind,Except.bind,pure,Except.pure]

theorem selected (schemas : Collection ms fs) (src : Chosen fs word u) :
    entryField fs ns (.group word) = .ok (fields ns u) := by
  have part_ : entryPart fs word = .ok u.entry := (part_iff schemas).mpr (.inl ⟨u,src,packed_eq⟩)
  simp only [entryField,part_,bind,Except.bind,zipped]
  unfold fields
  refine all ?_
  rintro ⟨x,i⟩ at_
  obtain ⟨_,_,mem,_⟩ := src
  exact actual schemas mem (List.mem_zipIdx_iff_getElem?.mp at_)

theorem at_index {i : Nat} : (fields ns u)[i]? = some out ↔
    ∃ x, u.frame.fields[i]? = some x ∧ out = .slot (formal ns u x i) := by
  simp only [fields,List.getElem?_map,List.getElem?_zipIdx]
  cases u.frame.fields[i]? <;> simp [eq_comm]

theorem stored {i : Nat} (schemas : Collection ms fs) (ref : Chosen fs word u) (pos : u.frame.fields[i]? = some x) :
    ∃ args : List Field, entryField fs ns (.group word) = .ok args ∧ args.length = u.frame.fields.length ∧
      args[i]? = some (Field.slot (formal ns u x i)) :=
  ⟨_,selected schemas ref,by simp [fields],at_index.mpr ⟨_,pos,rfl⟩⟩

end ViveProofs.CoreSyntax.Schemas.Groups

