-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Member

/-! Explicit frame states have the live masks they declare. The
    occupancy of each expanded member agrees with selection
    at the same field index. Distinct states have different masks. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use resolve)
open Vive.SourceSlots (Field)

def mask (u : Use) := u.frame.fields.map u.active
def requested (f : Frame) (ls : List String) := f.fields.map (fun x => ls.contains x.name)

theorem realizes (ok : Representable f ls) : mask ⟨f,some ls⟩ = requested f ls := by
  apply List.map_congr_left
  intro x mem
  apply Bool.eq_iff_iff.mpr
  rw [active_iff (u := ⟨f,some ls⟩) mem,List.contains_iff_mem]
  exact ⟨And.left,fun h => ⟨h,ok _ mem h⟩⟩

theorem explicit_mask (source : Proper f) (live : (n,ls) ∈ f.states) :
    mask ⟨f,some ls⟩ = requested f ls := realizes (source.active _ _ live)

theorem blank_mask (f : Frame) : mask ⟨f,some []⟩ = List.replicate f.fields.length false := by
  rw [realizes (by simp [Representable])]
  simp [requested]
  generalize f.fields = fields
  induction fields <;> simp [List.replicate_succ, *]

theorem full_mask (f : Frame) : mask ⟨f,none⟩ = f.fields.map (fun x => x.type.isSome) := rfl

theorem distinct_masks (source : Ready f) (one : (n,ls) ∈ f.states) (two : (m,rs) ∈ f.states) (ne : n ≠ m) :
    mask ⟨f,some ls⟩ ≠ mask ⟨f,some rs⟩ := by
  rw [explicit_mask source.toProper one,explicit_mask source.toProper two]
  obtain ⟨name,member,diff⟩ := source.separate one two ne
  obtain ⟨field,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨i,index⟩ := List.getElem?_of_mem mem
  intro eq
  have at_ := congrArg (fun ts : List Bool => ts[i]?) eq
  simp only [requested,List.getElem?_map,index,Option.map_some,Option.some.injEq] at at_
  have same : ls.contains field.name = rs.contains field.name := Option.some.inj at_
  apply diff
  rw [←List.contains_iff_mem,←List.contains_iff_mem,same]

def entryMask (slots : List Vive.Source.Field) := slots.filterMap fun
  | .slot f => some f.live
  | _ => none

theorem entry_mask : entryMask (Groups.fields ns u) = mask u := by
  rw [←Groups.actual]
  simp only [entryMask,List.filterMap_map,Function.comp_def,Vive.Frontend.Layouts.inputGroup,Groups.bind_slots,mask]
  have eq := congrArg (List.map u.active) (List.zipIdx_map_fst 0 u.frame.fields)
  simpa [List.map_map,Function.comp_def,-List.zipIdx_map_fst] using eq

theorem selected_masks (ns : Option String) (schemas : Collection ms frames) (frame : f ∈ frames)
    (a : (n,ls) ∈ f.states) (b : (m,rs) ∈ f.states) (ne : n ≠ m)
    (key : Clear f.key) (first : Ref left f.key (some n)) (second : Ref right f.key (some m)) :
    ∃ p q, resolve frames left = .ok p ∧ resolve frames right = .ok q ∧
      p.frame = f ∧ q.frame = f ∧
      Vive.Frontend.Layouts.entryField frames ns (.group left) = .ok (some f,Groups.fields ns p) ∧
      Vive.Frontend.Layouts.entryField frames ns (.group right) = .ok (some f,Groups.fields ns q) ∧
      entryMask (Groups.fields ns p) = requested f ls ∧ entryMask (Groups.fields ns q) = requested f rs ∧
      entryMask (Groups.fields ns p) ≠ entryMask (Groups.fields ns q) := by
  simp only [entry_mask]
  have ready := schemas.ready frame
  have x : Chosen frames left ⟨f,some ls⟩ := ⟨_,⟨first,key⟩,frame,.named a⟩
  have y : Chosen frames right ⟨f,some rs⟩ := ⟨_,⟨second,key⟩,frame,.named b⟩
  exact ⟨_,_,(resolve_iff schemas first.marker).mpr x,(resolve_iff schemas second.marker).mpr y,
    rfl,rfl,Groups.selected schemas x,Groups.selected schemas y,
    explicit_mask ready.toProper a,explicit_mask ready.toProper b,distinct_masks ready a b ne⟩

end ViveProofs.CoreSyntax.Schemas

