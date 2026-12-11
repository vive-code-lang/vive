-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Member
import ViveProofs.CoreSyntax.Header.Frame

/-! Expand each entry item in source order. Parsed group tokens
    always start with %. Capabilities and individual fields keep
    their positions relative to the new storage groups. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame Use entryPart)
open Vive.Frontend.Layouts (MemberNames entryField)
open Vive.Source (Field Formal)
open Layouts (Segments)
open Header (bind_iff)

def WellFormed : Field → Prop
  | .group token => marked '%' token
  | .capability token => marked '@' token
  | .slot f => Header.Name f.name ∧ f.brand = none

theorem valid_item (h : Header.EntryItem tok val item) : WellFormed item := by
  cases h
  case group cs eq | capability cs eq => rw [WellFormed,marked,eq]; rfl
  case typed => unfold Header.typed; split <;> exact ⟨by assumption,rfl⟩
  case bare valid => exact ⟨valid,rfl⟩

theorem valid_entry (h : Header.Entry ws items) : ∀ f ∈ items, WellFormed f := by
  induction h with
  | nil => simp
  | ordinary _ x _ ih | value _ x _ ih => exact List.forall_mem_cons.mpr ⟨valid_item x,ih⟩

theorem valid_typed (h : Header.TypedEntry mode ws slots) : ∀ f ∈ slots, WellFormed (.slot f) := by
  induction h with
  | done => simp
  | marked _ _ ih => exact ih
  | typed _ slot _ _ ih => exact List.forall_mem_cons.mpr ⟨valid_item slot,ih⟩
  | share _ name _ ih => exact List.forall_mem_cons.mpr ⟨⟨name.1,(ih _ (.head _)).2⟩,ih⟩

theorem valid_header (h : Header.Frame ws sig) : ∀ f ∈ sig.entry, WellFormed f := by
  cases h with
  | frame _ _ _ places => exact valid_entry places
  | grouped _ _ places =>
    intro f mem
    obtain ⟨arg,here,rfl⟩ := List.mem_map.mp mem
    exact valid_typed places.slots arg here

def Spec (fs : List Frame) (ns : MemberNames) (word : String) (out : List Field) :=
  ∃ u, Chosen fs word u ∧ out = fields ns u

theorem group_iff (schemas : Collection ms fs) (yes : marked '%' word) :
    entryField fs ns (.group word) = .ok out ↔ Spec fs ns word out := by
  constructor
  · intro ok
    obtain ⟨part,read,_⟩ := bind_iff.mp ok
    rcases (part_iff schemas).mp read with ⟨u,sel,_⟩ | ⟨no,_⟩
    · exact ⟨u,sel,Except.ok.inj (ok.symm.trans (selected schemas sel))⟩
    · contradiction
  · rintro ⟨u,sel,rfl⟩; exact selected schemas sel

def EmptySlot (w : String) := w = "-" ∨ marked '@' w

private theorem malformed (schemas : Collection ms fs) (off : ¬marked '%' word) :
    entryField fs ns (.group word) = .ok out ↔ EmptySlot word ∧ out = [] := by
  have part_ : entryPart fs word = .ok (atom word) := (part_iff schemas).mpr (.inr ⟨off,rfl⟩)
  simp only [entryField,part_,atom,EmptySlot,marked,bind,Except.bind]
  split <;> simp_all [Vive.Frontend.Layouts.member,List.mapM_cons,pure,Except.pure,bind,Except.bind,eq_comm]

def Item (fs : List Frame) (ns : MemberNames) (item : Field) (out : List Field) :=
  match item with
  | .group w => Spec fs ns w out ∨ (¬marked '%' w ∧ EmptySlot w ∧ out = [])
  | _ => out = [item]

theorem item_iff (schemas : Collection ms fs) : entryField fs ns f = .ok out ↔ Item fs ns f out := by
  cases f with
  | group w =>
    by_cases use_ : marked '%' w
    · simp only [Item,group_iff schemas use_,use_,not_true_eq_false,false_and,or_false]
    · have no : ¬Spec fs ns w out := by rintro ⟨_,sel,_⟩; exact use_ sel.marker
      simp [Item,malformed schemas use_,use_,no]
  | slot _ | capability _ => simp [entryField,Item,eq_comm]

def Entry (fs : List Frame) (ns : MemberNames) := Segments (Item fs ns)

theorem input_iff (schemas : Collection ms fs) :
    List.flatMapM (entryField fs ns) input = .ok out ↔ Entry fs ns input out :=
  Segments.flatMapM_iff (fun _ _ => item_iff schemas)

def Expanded (fs : List Frame) (ns : MemberNames) (original : List Field) (f : Field) :=
  ∃ (word : String) (u : Use) (i : Nat) (x : Vive.SourceSlots.Field), Field.group word ∈ original ∧ Chosen fs word u ∧
    u.frame.fields[i]? = some x ∧ f = .slot (formal ns u x i)

theorem Entry.origin (input : Entry fs ns original expanded) (mem : f ∈ expanded) :
    f ∈ original ∨ Expanded fs ns original f := by
  obtain ⟨parts,match_,rfl⟩ := input
  obtain ⟨part,pm,here⟩ := List.mem_flatten.mp mem
  obtain ⟨orig,in_,ok⟩ := match_.member pm
  cases orig with
  | slot _ | capability _ =>
    cases ok
    rw [List.mem_singleton.mp here]
    exact .inl in_
  | group w =>
    rcases ok with ⟨u,sel,rfl⟩ | ⟨_,_,rfl⟩
    · obtain ⟨i,hit⟩ := List.getElem?_of_mem here
      obtain ⟨x,found,eq⟩ := at_index.mp hit
      exact .inr ⟨_,u,i,x,in_,sel,found,eq⟩
    · contradiction

end ViveProofs.CoreSyntax.Schemas.Groups

