-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts.Groups
import ViveProofs.CoreSyntax.Frame.Entry
import ViveProofs.Text.Scan

/-! A grouped exit uses a declared input frame. When a name belongs
    to a hidden member, an individual exit needs a visible namesake. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use)
open Vive.Frontend.Layouts (Layout exitPart resultGroup resultNames)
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

private theorem resultNames_iff (xs : List α) (name? : α → Option String) :
    (resultNames width xs name?).get.get n ↔ ∃ x ∈ xs, name? x = some n := by
  have query (x : Option String) : x.any (· == n) ↔ x = some n := by cases x <;> simp
  unfold resultNames
  split <;> simp [Thunk.pure,Thunk.get,↓List.anyM_pure,Id.run,List.any_eq_true,query,Vive.Analysis.withMembers]

private theorem visible (hidden : Private caller n) :
    (caller.openNames width).get.get n ↔ VisibleSlot caller n := by
  obtain ⟨f,mem,diff,_⟩ := hidden
  have external : ¬caller.frames.all (·.origin == caller.origin) := by
    simp only [List.all_eq_true,beq_iff_eq]
    exact fun same => diff (same _ mem)
  simp only [Layout.openNames,if_neg external,resultNames_iff]
  constructor
  · rintro ⟨_ | _ | _,mem,eq⟩ <;> simp at eq
    exact ⟨_,mem,eq⟩
  · rintro ⟨x,mem,rfl⟩
    exact ⟨.slot x,mem,rfl⟩

private theorem ordinary (off : ¬marked '%' w) :
    (exitPart fs caller width).get w = .ok ts ↔ (Private caller (fieldName w) → VisibleSlot caller (fieldName w)) ∧ ts = [w] := by
  have plain : ¬Vive.Source.hasMarker w '%' := fun h => off (marked_iff.mp h)
  have name_ : Vive.Text.before w ':' = fieldName w := by rw [Text.before_eq,Text.takeWhile];rfl
  let n := fieldName w
  let test := fun f : Frame => f.hides caller.origin n && f.fields.any (·.name == n)
  have hidden : Private caller n ↔ (caller.frames.find? test).isSome := by
    simp [Private,test,Frame.hides,List.any_eq_true,and_assoc]
  simp only [exitPart,exitPart.read,if_neg plain,name_,←show n = fieldName w from rfl]
  cases found : caller.frames.find? test with
  | none =>
    have no : ¬Private caller n := by simp [hidden,found]
    split <;> simp [no,pure,Except.pure,bind,Except.bind] <;> exact eq_comm
  | some _ =>
    have yes : Private caller n := by simp [hidden,found]
    simp only [yes,true_implies,←visible (width := width) yes]
    split <;> simp_all [bind,Except.bind,pure,Except.pure] <;> exact eq_comm

theorem exit_part (schemas : Collection ms fs) :
    (exitPart fs caller width).get w = .ok ts ↔ ResultPart fs caller (resultGroup (some caller.origin)) w ts := by
  by_cases h : marked '%' w
  · have hit : w.startsWith "%" := marked_iff.mpr h
    simp only [ResultPart,h,not_true_eq_false,false_and,or_false,
      exitPart,exitPart.read,Text.isPrefixOf_eq,hit,if_true,bind_iff,resolve_iff schemas hit]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    split <;> simp_all [resultNames_iff,Contains,bind,Except.bind,pure,Except.pure] <;> exact eq_comm
  · have no (u) : ¬Chosen fs w u := fun sel => h sel.marker
    simp [ordinary h,ResultPart,no,h]

theorem exit_iff (schemas : Collection ms fs) :
    List.flatMapM (exitPart fs caller width).get ws = .ok ts ↔ Segments (ResultPart fs caller (resultGroup (some caller.origin))) ws ts :=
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

theorem exit_public (schemas : Collection ms fs) (words : List.flatMapM (exitPart fs caller width).get ws = .ok ts)
    (member : w ∈ ws) (off : ¬marked '%' w) (secret : Private caller (fieldName w)) :
    VisibleSlot caller (fieldName w) := by
  obtain ⟨_,parts,_⟩ := (exit_iff schemas).mp words
  obtain ⟨_,_,part⟩ := parts.target member
  rcases part with ⟨u,sel,_⟩ | ⟨_,safe,_⟩
  · exact False.elim (off sel.marker)
  · exact safe secret

end ViveProofs.CoreSyntax.Schemas
