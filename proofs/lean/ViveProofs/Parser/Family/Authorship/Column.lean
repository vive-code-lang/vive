-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Authorship.Site
import Vive.Surface.Frame.Family.Fragment

/-! Replaying a sequence of replacements preserves the order
    of scalar columns. The column after a rendered row maps to
    the same boundary of its authored field. Generated markers
    and lookup rows retain their pre-splice diagnostic column. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts)
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily DeclarationFamilies FamilyBody)
namespace Authorship
open Vive.Surface.Frame (Replacement)

private theorem mono_edit (h : i ≤ j) (r : Replacement) : r.original i ≤ r.original j := by
  unfold Replacement.original
  split <;> split <;> try split <;> try split
  all_goals omega

private theorem mono (xs : List Replacement) (hi : i ≤ j) :
    xs.foldl (fun off change => change.original off) i ≤ xs.foldl (fun off change => change.original off) j := by
  induction xs generalizing i j with
  | nil => exact hi
  | cons e _ ih => exact ih (mono_edit hi e)

theorem ordered (o : RowOrigin) (hi : i ≤ j) : o.column i ≤ o.column j :=
  Nat.succ_le_succ (mono o.changes (Nat.sub_le_sub_right hi 1))

theorem Mapped.boundary (h : Mapped raw r) (k : Nat) :
    r.origin.column (r.text.length + k + 1) = raw.length + k + 1 := by
  obtain ⟨row,_,len,map⟩ := h
  have end_ := map.end_ k
  rw [←len] at end_
  exact end_

theorem Mapped.bound (h : Mapped raw r) (inside : col ≤ r.text.length+1) : r.origin.column col ≤ raw.length+1 := by
  rw [←h.boundary 0]
  exact ordered _ inside

theorem Generated.column (h : Generated path src r) (positive : 0 < i) : r.origin.column i = i := by
  unfold RowOrigin.column
  rw [changes h,List.foldl_nil]
  omega

open Vive.Source (Line)
open Vive.Surface.Frame renaming Expansion → Image

open Vive.Surface.Frame.FamilyFragment.Body (align)
open Vive.Surface.Frame.FamilyBody (padding)

def Placed (texts : Texts) (path : String) (row : ExpandedRow) :=
  ∃ leaf width, Original texts path leaf ∧ row = align leaf width

def unindent (r : ExpandedRow) (width col : Nat) :=
  if width = padding r.text then col
  else (Replacement.original ⟨0,padding r.text,width⟩ (col-1)) + 1

theorem aligned (r : ExpandedRow) (width col : Nat) :
    (align r width).origin.file = r.origin.file ∧ (align r width).origin.number = r.origin.number ∧
      (align r width).origin.column col = r.origin.column (unindent r width col) := by
  by_cases same : width = padding r.text <;>
    simp [align,unindent,same,RowOrigin.column]

theorem aligned_text (r : ExpandedRow) (width : Nat) :
    (align r width).text.drop width = r.text.trimLeft := by
  apply String.ext
  rw [Text.drop_eq]
  unfold align
  dsimp only
  split
  · rename_i same
    rw [beq_iff_eq.mp same,Body.padding_eq,Text.trimLeft]
    have joined := List.takeWhile_append_dropWhile (p:=Char.isWhitespace) (l:=r.text.toList)
    have eq := congrArg (fun xs => xs.drop (r.text.toList.takeWhile Char.isWhitespace).length) joined.symm
    simpa only [List.drop_left] using eq
  · change (List.replicate width ' ' ++ r.text.trimLeft.toList).drop width = _
    simp

/-- Every column from the first non-space onwards maps to its
    pre-splice position, including the end of the line. -/
theorem aligned_offset (r : ExpandedRow) (width k : Nat) :
    (align r width).origin.column (width+k+1) = r.origin.column (padding r.text+k+1) := by
  rw [(aligned r width _).2.2]
  congr 1
  unfold unindent Replacement.original
  dsimp only
  split <;> try split <;> try split
  all_goals omega

theorem Mapped.alignedBoundary (h : Mapped raw r) (width k : Nat) :
    (align r width).origin.column ((align r width).text.length+k+1) = raw.length+k+1 := by
  have len : r.text.length = padding r.text + r.text.trimLeft.length := by
    rw [Body.padding_eq,Text.trimLeft]
    change r.text.toList.length = _ + (r.text.toList.dropWhile Char.isWhitespace).length
    rw [←List.length_append,List.takeWhile_append_dropWhile]
  have target : (align r width).text.length = width + r.text.trimLeft.length := by
    unfold align
    dsimp only
    split
    · rename_i same; rw [beq_iff_eq.mp same]; exact len
    · simp [String.length_append]
  rw [target,Nat.add_assoc width,aligned_offset,←Nat.add_assoc,←len,h.boundary]

def Relocated (texts : Texts) (r : ExpandedRow) (line moved : Line) :=
  moved.content = line.content ∧ 0 < moved.column ∧ ∃ src raw,
    (moved.file.getD "<source>",src) ∈ texts ∧ Field src moved.number raw ∧
      ∃ leaf width, r = align leaf width ∧
        ((Mapped raw leaf ∧ (line.column ≤ r.text.length+1 → moved.column ≤ raw.length+1)) ∨
          (Generated (line.file.getD "<source>") src leaf ∧
            (0 < line.column → moved.column = unindent leaf width line.column)))

theorem locate {e : Image} {line : Line} (origin : Placed texts (line.file.getD "<source>") r)
    (site : e.site? line.number = some r.origin) : Relocated texts r line (e.locate line) := by
  obtain ⟨leaf,width,⟨src,raw,file,field,role⟩,rfl⟩ := origin
  obtain ⟨name,num,col⟩ := aligned leaf width line.column
  rw [Image.locate,site]
  have path : (((align leaf width).origin.file <|> line.file).getD "<source>",src) ∈ texts := by
    rw [name]
    cases at_ : leaf.origin.file <;> simpa [at_] using file
  refine ⟨rfl,Nat.zero_lt_succ _,src,raw,path,by simpa only [num] using field,leaf,width,rfl,?_⟩
  rcases role with h|h
  · refine .inl ⟨h,fun hi => ?_⟩
    rw [←h.alignedBoundary width 0]
    exact ordered _ hi
  · refine .inr ⟨h,fun hi => col.trans (h.column ?_)⟩
    unfold unindent
    split <;> omega

end Authorship

end ViveProofs.Parser.Family
