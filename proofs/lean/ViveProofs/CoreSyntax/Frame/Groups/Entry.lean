-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Member
import ViveProofs.CoreSyntax.Header.Frame

/-! Expand each entry item in source order. Parsed group tokens
    always start with %. Capabilities and individual fields keep
    their positions relative to the new storage groups. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame Use)
open Vive.Frontend.Layouts (entryField)
open Vive.Source (Field Formal)
open Layouts (Matches)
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

theorem valid_typed (h : Header.TypedEntry mode ws slots) : ∀ f ∈ slots, WellFormed f := by
  induction h with
  | done => simp
  | marked _ _ ih => exact ih
  | typed _ slot _ _ ih => exact List.forall_mem_cons.mpr ⟨valid_item slot,ih⟩
  | share _ name _ ih => exact List.forall_mem_cons.mpr ⟨⟨name.1,(ih _ (.head _)).2⟩,ih⟩

theorem valid_header (h : Header.Frame ws sig) : ∀ f ∈ sig.entry, WellFormed f := by
  cases h with
  | frame _ _ _ places => exact valid_entry places
  | grouped _ _ places => exact valid_typed places.slots

abbrev Piece := Option Frame × List Field

def Spec (fs : List Frame) (ns : Option String) (word : String) (out : Piece) :=
  ∃ u, Chosen fs word u ∧ out = (some u.frame,fields ns u)

theorem group_iff (schemas : Collection ms fs) (yes : marked '%' word) :
    entryField fs ns (.group word) = .ok out ↔ Spec fs ns word out := by
  have sign : word.startsWith "%" := marked_iff.mpr yes
  simp only [entryField,Text.isPrefixOf_eq,sign,if_true,bind_iff,resolve_iff schemas sign,pure,Except.pure,Spec,actual,Except.ok.injEq]
  simp only [eq_comm]

def EmptySlot (w : String) := w = "-" ∨ marked '@' w

private theorem malformed (off : ¬marked '%' word) :
    entryField fs ns (.group word) = .ok out ↔ EmptySlot word ∧ out = (none,[]) := by
  have no : ¬Vive.Source.hasMarker word '%' := fun h => off (marked_iff.mp h)
  have cap : Vive.Source.hasMarker word '@' ↔ marked '@' word := marked_iff
  simp only [entryField,if_neg no,pure_bind,Bool.or_eq_true,beq_iff_eq,cap,EmptySlot]
  split <;> simp_all [pure,Except.pure] <;> exact eq_comm

def Item (fs : List Frame) (ns : Option String) (item : Field) (out : Piece) :=
  match item with
  | .group w => Spec fs ns w out ∨ (¬marked '%' w ∧ EmptySlot w ∧ out = (none,[]))
  | _ => out = (none,[item])

theorem item_iff (schemas : Collection ms fs) : entryField fs ns f = .ok out ↔ Item fs ns f out := by
  cases f with
  | group w =>
    by_cases use_ : marked '%' w
    · simp only [Item,group_iff schemas use_,use_,not_true_eq_false,false_and,or_false]
    · have no : ¬Spec fs ns w out := by rintro ⟨_,sel,_⟩; exact use_ sel.marker
      simp [Item,malformed use_,use_,no]
  | slot _ | capability _ => simp [entryField,Item,eq_comm]

theorem input_iff (schemas : Collection ms fs) :
    List.mapM (entryField fs ns) input = .ok parts ↔ Matches (Item fs ns) input parts :=
  Matches.mapM_iff (fun _ _ => item_iff schemas)

def Entry (fs : List Frame) (ns : Option String) (input out : List Field) :=
  ∃ parts, Matches (Item fs ns) input parts ∧ out = parts.flatMap Prod.snd

theorem Entry.of_parts (shape : Matches (Item fs ns) input parts) (same : out = parts.flatMap Prod.snd) :
    Entry fs ns input out := ⟨parts,shape,same⟩

theorem Entry.preserves (h : Entry fs ns xs ys) (get : List Field → List α)
    (add : ∀ a b, get (a ++ b) = get a ++ get b)
    (one : ∀ f z, Item fs ns f z → get z.2 = get [f]) : get ys = get xs := by
  obtain ⟨_,parts,rfl⟩ := h
  induction parts with
  | nil => rfl
  | cons item _ ih => rw [List.flatMap_cons,add,one _ _ item,ih,←add]; rfl

def Expanded (fs : List Frame) (ns : Option String) (original : List Field) (f : Field) :=
  ∃ (word : String) (u : Use) (i : Nat) (x : Vive.SourceSlots.Field), Field.group word ∈ original ∧ Chosen fs word u ∧
    u.frame.fields[i]? = some x ∧ f = .slot (formal ns u x i)

theorem Entry.origin (input : Entry fs ns original expanded) (mem : f ∈ expanded) :
    f ∈ original ∨ Expanded fs ns original f := by
  obtain ⟨parts,match_,rfl⟩ := input
  obtain ⟨part,pm,here⟩ := List.mem_flatMap.mp mem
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

