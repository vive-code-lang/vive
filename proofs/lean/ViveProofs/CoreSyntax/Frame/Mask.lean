-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Entry

/-! Explicit frame states have the live masks they declare. The
    occupancy of each expanded member agrees with selection
    at the same field index. Distinct states have different masks. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use entry resolve)
open Vive.SourceSlots (Field)

def mask (u : Use) := u.frame.fields.map u.active
def requested (f : Frame) (ls : List String) := f.fields.map (fun x => ls.contains x.name)

theorem chosen_entry (schemas : Collection ms fs) (c : Chosen fs w u) :
    entry fs [w] = .ok u.frame.slots := by
  apply (entry_iff schemas).mpr
  refine ⟨[brands u.frame],.cons (.inl ⟨u,c,rfl⟩) .nil,?_⟩
  simp [brands,slotAt,Frame.slots]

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

theorem full_mask (f : Frame) : mask ⟨f,none⟩ = f.fields.map (fun x => x.kind != .vacant) := rfl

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

theorem selected_masks (schemas : Collection ms frames) (frame : f ∈ frames)
    (a : (n,ls) ∈ f.states) (b : (m,rs) ∈ f.states) (ne : n ≠ m)
    (first : Ref left f.name (some n)) (second : Ref right f.name (some m)) :
    ∃ p q, resolve frames left = .ok p ∧ resolve frames right = .ok q ∧
      entry frames [left] = .ok f.slots ∧ entry frames [right] = .ok f.slots ∧
      mask p = requested f ls ∧ mask q = requested f rs ∧ mask p ≠ mask q := by
  have ready := schemas.ready frame
  have x : Chosen frames left ⟨f,some ls⟩ := ⟨_,first,frame,.named a⟩
  have y : Chosen frames right ⟨f,some rs⟩ := ⟨_,second,frame,.named b⟩
  exact ⟨_,_,(resolve_iff schemas first.marker).mpr x,(resolve_iff schemas second.marker).mpr y,
    chosen_entry schemas x,chosen_entry schemas y,
    explicit_mask ready.toProper a,explicit_mask ready.toProper b,distinct_masks ready a b ne⟩

end ViveProofs.CoreSyntax.Schemas

