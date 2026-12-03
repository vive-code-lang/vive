-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Storage

/-! The entry is the concatenation of lexical parts. A frame
    reference contributes every physical field and its brand.
    A capability or empty marker contributes no argument. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use Entry entryPart entry)
open Vive.FrameCalls (Slot)
open Layouts (Matches)
open Header (bind_iff)

def marked (c : Char) (w : String) := w.toList.head? = some c

theorem marked_iff {w : String} : w.startsWith (String.singleton c) ↔ marked c w := by
  rw [Text.startsWith_iff,marked,List.head?_eq_some_iff]
  rfl

theorem Chosen.marker (sel : Chosen fs w u) : marked '%' w := by
  obtain ⟨_,form,_⟩ := sel
  exact marked_iff.mp form.marker

def fieldName (w : String) := String.mk (w.toList.takeWhile (· != ':'))

def atom (w : String) : Entry :=
  let slots := if w = "-" ∨ w.toList.head? = some '@' then [] else [⟨fieldName w,none⟩]
  ⟨[w],slots⟩

def tokens (u : Use) := u.frame.fields.map (fun x => (storage u x).token)

def brands (f : Frame) := f.fields.zipIdx.map (fun (x,i) => slotAt f i x)

def packed (u : Use) : Entry := ⟨tokens u,brands u.frame⟩

theorem packed_eq {u : Use} : u.entry = packed u := by
  unfold Use.entry packed tokens
  have tok : Vive.FrameSyntax.spell u = (fun x => (storage u x).token) := funext (spelling u)
  rw [tok]; rfl

def Part (fs : List Frame) (w : String) (e : Entry) :=
  (∃ u, Chosen fs w u ∧ e = packed u) ∨ (¬marked '%' w ∧ e = atom w)

private theorem literal {w : String} (plain : ¬w.startsWith "%") : entryPart fs w = .ok (atom w) := by
  have cap : w.startsWith "@" ↔ w.toList.head? = some '@' := marked_iff
  have name_ : (w.splitOn ":").head! = fieldName w := Text.splitOn_head w ':'
  simp [entryPart,atom,plain,cap,name_,pure,Except.pure,bind,Except.bind]

theorem part_iff (schemas : Collection ms fs) : entryPart fs w = .ok e ↔ Part fs w e := by
  by_cases use_ : marked '%' w
  · have h : w.startsWith "%" := marked_iff.mpr use_
    simp [entryPart,h,bind_iff,pure,Except.pure,resolve_iff schemas h,packed_eq,Part,use_]
    simp [eq_comm]
  · have plain : ¬ w.startsWith "%" := fun h => use_ (marked_iff.mp h)
    have no : ∀ u, ¬Chosen fs w u := fun _ sel => use_ sel.marker
    simp [literal plain,Part,use_,no,eq_comm]

def Input (fs : List Frame) (words : List String) (e : Entry) :=
  ∃ parts, Matches (Part fs) words parts ∧ e = ⟨parts.flatMap Entry.tokens,parts.flatMap Entry.slots⟩

theorem entry_iff (schemas : Collection ms fs) : entry fs words = .ok e ↔ Input fs words e := by
  have map {parts} : words.mapM (entryPart fs) = .ok parts ↔ Matches (Part fs) words parts :=
    Matches.mapM_iff (fun _ _ => part_iff schemas)
  simp [entry,bind_iff,map,Input,pure,Except.pure]
  simp [eq_comm]

def From (fs : List Frame) (words : List String) (slot : Slot) :=
  ∃ w ∈ words, ∃ u i field, Chosen fs w u ∧ u.frame.fields[i]? = some field ∧ slot = slotAt u.frame i field

theorem Input.branded (args : Input fs words e) (member : s ∈ e.slots) (brand : s.brand = some b) : From fs words s := by
  obtain ⟨parts,ms_,rfl⟩ := args
  obtain ⟨part,pm,where_⟩ := List.mem_flatMap.mp member
  obtain ⟨w,wm,some_⟩ := ms_.member pm
  rcases some_ with ⟨u,selected,rfl⟩ | ⟨_,rfl⟩
  · obtain ⟨⟨field,i⟩,at_,same⟩ := List.mem_map.mp where_
    exact ⟨w,wm,u,i,field,selected,List.mem_zipIdx_iff_getElem?.mp at_,same.symm⟩
  · simp only [atom] at where_
    split at where_
    · contradiction
    · have e := List.mem_singleton.mp where_
      rw [e] at brand
      cases brand

end ViveProofs.CoreSyntax.Schemas

