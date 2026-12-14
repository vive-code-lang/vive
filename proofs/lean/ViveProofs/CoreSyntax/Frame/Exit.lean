-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts.Groups
import ViveProofs.CoreSyntax.Frame.Entry
import ViveProofs.Text.Scan

/-! A grouped exit uses a declared input frame. When a name belongs
    to a hidden member, an individual exit needs a visible namesake. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use)
open Vive.Frontend.Layouts (Layout exitPart resultGroup)
open Layouts (Segments)
open Header (bind_iff)

def Contains (caller : Layout) (fr : Frame) := ∃ f ∈ caller.frames, f.key = fr.key

def Private (caller : Layout) (name : String) :=
  ∃ f ∈ caller.frames, f.origin ≠ caller.origin ∧ name ∉ f.exposed ∧ ∃ x ∈ f.fields, x.name = name

def VisibleSlot (caller : Layout) (name : String) :=
  ∃ x : Vive.Source.Formal, .slot x ∈ caller.entry ∧ x.name = name

def ResultPart (frames : List Frame) (caller : Layout) (render : Use → List String) (w : String) (ts : List String) :=
  (∃ u, Chosen frames w u ∧ Contains caller u.frame ∧ ts = render u) ∨
  (¬marked '%' w ∧ (Private caller (fieldName w) → VisibleSlot caller (fieldName w)) ∧ ts = [w])

private theorem visible (caller : Layout) (n : String) :
    caller.entry.any (fun | .slot x => x.name == n | _ => false) ↔ VisibleSlot caller n := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨_ | _ | _,mem,eq⟩ <;> simp at eq
    exact ⟨_,mem,eq⟩
  · rintro ⟨x,mem,rfl⟩
    exact ⟨.slot x,mem,by simp⟩

private theorem ordinary (off : ¬marked '%' w) :
    exitPart fs caller w = .ok ts ↔ (Private caller (fieldName w) → VisibleSlot caller (fieldName w)) ∧ ts = [w] := by
  have plain : ¬Vive.Source.hasMarker w '%' := fun h => off (marked_iff.mp h)
  have name_ : Vive.Text.before w ':' = fieldName w := by rw [Text.before_eq,Text.takeWhile];rfl
  let n := fieldName w
  let test := fun f : Frame => f.hides caller.origin n && f.fields.any (·.name == n)
  have hidden : Private caller n ↔ ∃ f ∈ caller.frames, test f := by
    simp [Private,test,Frame.hides,List.any_eq_true,and_assoc]
  simp only [exitPart,if_neg plain,name_,←show n = fieldName w from rfl]
  cases found : caller.frames.find? test with
  | none =>
    have no : ¬Private caller n := by
      rintro h
      obtain ⟨f,mem,hit⟩ := hidden.mp h
      exact List.find?_eq_none.mp found f mem hit
    simp [no,pure,Except.pure,bind,Except.bind,eq_comm]
  | some f =>
    have yes := hidden.mpr ⟨f,List.mem_of_find?_eq_some found,List.find?_some found⟩
    simp only [yes,true_implies,←visible]
    split
    · rename_i hit
      exact ⟨fun e => ⟨hit,(Except.ok.inj e).symm⟩,fun h => congrArg Except.ok h.2.symm⟩
    · rename_i miss
      constructor
      · intro bad; cases bad
      · exact fun h => False.elim (miss h.1)

theorem exit_part (schemas : Collection ms fs) :
    exitPart fs caller w = .ok ts ↔ ResultPart fs caller (resultGroup (some caller.origin)) w ts := by
  by_cases h : marked '%' w
  · have hit : w.startsWith "%" := marked_iff.mpr h
    simp only [ResultPart,h,not_true_eq_false,false_and,or_false,
      exitPart,Text.isPrefixOf_eq,hit,if_true,bind_iff,resolve_iff schemas hit]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    have all : caller.frames.any (·.key == u.frame.key) ↔ Contains caller u.frame := by
      simp [Contains,List.any_eq_true]
    split <;> simp_all [bind,Except.bind,pure,Except.pure] <;> exact eq_comm
  · have no (u) : ¬Chosen fs w u := fun sel => h sel.marker
    simp [ordinary h,ResultPart,no,h]

theorem exit_iff (schemas : Collection ms fs) :
    List.flatMapM (exitPart fs caller) ws = .ok ts ↔ Segments (ResultPart fs caller (resultGroup (some caller.origin))) ws ts :=
  Segments.flatMapM_iff (fun _ _ => exit_part schemas)

theorem exit_contains (schemas : Collection ms fs) (words : Segments (ResultPart fs caller render) ws ts)
    (member : w ∈ ws) (sel : Chosen fs w u) : Contains caller u.frame := by
  obtain ⟨_,parts,_⟩ := words
  obtain ⟨_,_,part⟩ := parts.target member
  rcases part with ⟨other,alt,has,_⟩ | ⟨off,_⟩
  · have same := (resolve_iff schemas (marked_iff.mpr sel.marker)).mpr sel
    have eq := Except.ok.inj (same.symm.trans ((resolve_iff schemas (marked_iff.mpr sel.marker)).mpr alt))
    simpa [eq] using has
  · exact False.elim (off sel.marker)

theorem exit_public (schemas : Collection ms fs) (words : List.flatMapM (exitPart fs caller) ws = .ok ts)
    (member : w ∈ ws) (off : ¬marked '%' w) (secret : Private caller (fieldName w)) :
    VisibleSlot caller (fieldName w) := by
  obtain ⟨_,parts,_⟩ := (exit_iff schemas).mp words
  obtain ⟨_,_,part⟩ := parts.target member
  rcases part with ⟨u,sel,_⟩ | ⟨_,safe,_⟩
  · exact False.elim (off sel.marker)
  · exact safe secret

end ViveProofs.CoreSyntax.Schemas
