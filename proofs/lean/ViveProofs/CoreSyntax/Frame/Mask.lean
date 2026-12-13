-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Entry

/-! Explicit frame states have the live masks they declare. The
    occupancy read from each emitted token agrees with membership
    at the same field index. Distinct states have different masks. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use spell entry resolve)
open Vive.SourceSlots (Field)

def mask (ts : List String) := ts.map (·.contains ':')
def requested (f : Frame) (ls : List String) := f.fields.map (fun x => ls.contains x.name)

theorem chosen_entry (schemas : Collection ms fs) (c : Chosen fs w u) :
    entry fs [w] = .ok u.frame.slots := by
  apply (entry_iff schemas).mpr
  refine ⟨[brands u.frame],.cons (.inl ⟨u,c,rfl⟩) .nil,?_⟩
  simp [brands,slotAt,Frame.slots]

theorem realizes (source : Proper f) (ok : Representable f ls) :
    mask (Use.mk f ls).tokens = requested f ls := by
  simp only [mask,Use.tokens,List.map_map,requested]
  apply List.map_congr_left
  intro x mem
  have valid := source.fields x mem
  apply Bool.eq_iff_iff.mpr
  change (spell ⟨f,ls⟩ x).contains ':' ↔ ls.contains x.name
  rw [live_iff valid,List.contains_iff_mem]
  exact ⟨And.left,fun h => ⟨h,ok _ mem h⟩⟩

theorem explicit_mask (source : Proper f) (live : (n,ls) ∈ f.states) :
    mask (Use.mk f ls).tokens = requested f ls := realizes source (source.active _ _ live)

theorem blank_mask (ok : Proper f) : mask (Use.mk f []).tokens = List.replicate f.fields.length false := by
  rw [realizes ok (by simp [Representable])]
  simp [requested]
  generalize f.fields = fields
  induction fields <;> simp [List.replicate_succ, *]

theorem full_mask (ok : Proper f) :
    mask (Use.mk f (names f)).tokens = f.fields.map (fun x => x.kind != .vacant) := by
  simp only [mask,Use.tokens,List.map_map]
  apply List.map_congr_left
  intro x mem
  have has : x.name ∈ names f := List.mem_map.mpr ⟨_,mem,rfl⟩
  apply Bool.eq_iff_iff.mpr
  change (spell ⟨f,names f⟩ x).contains ':' ↔ x.kind != .vacant
  simp [live_iff (ok.fields _ mem),Active,has]

theorem distinct_masks (source : Ready f) (one : (n,ls) ∈ f.states) (two : (m,rs) ∈ f.states) (ne : n ≠ m) :
    mask (Use.mk f ls).tokens ≠ mask (Use.mk f rs).tokens := by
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
      mask p.tokens = requested f ls ∧ mask q.tokens = requested f rs ∧ mask p.tokens ≠ mask q.tokens := by
  have ready := schemas.ready frame
  have x : Chosen frames left ⟨f,ls⟩ := ⟨_,first,frame,.named a⟩
  have y : Chosen frames right ⟨f,rs⟩ := ⟨_,second,frame,.named b⟩
  exact ⟨_,_,(resolve_iff schemas first.marker).mpr x,(resolve_iff schemas second.marker).mpr y,
    chosen_entry schemas x,chosen_entry schemas y,
    explicit_mask ready.toProper a,explicit_mask ready.toProper b,distinct_masks ready a b ne⟩

end ViveProofs.CoreSyntax.Schemas

