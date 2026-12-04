-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Authorship.Site

/-! Replaying a sequence of replacements preserves the order
    of scalar columns. The column after a rendered row maps to
    the same boundary of its authored field. Generated markers
    and lookup rows retain the incoming diagnostic column. -/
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

def Relocated (texts : Texts) (r : ExpandedRow) (line moved : Line) :=
  moved.content = line.content ∧ 0 < moved.column ∧ ∃ src raw,
    (moved.file.getD "<source>",src) ∈ texts ∧ Field src moved.number raw ∧
      ((Mapped raw r ∧ (line.column ≤ r.text.length+1 → moved.column ≤ raw.length+1)) ∨
        (Generated (line.file.getD "<source>") src r ∧ (0 < line.column → moved.column = line.column)))

theorem locate {e : Image} {line : Line} (origin : Original texts (line.file.getD "<source>") r)
    (site : e.site? line.number = some r.origin) : Relocated texts r line (e.locate line) := by
  obtain ⟨src,raw,file,field,role⟩ := origin
  rw [Image.locate,site]
  have path : ((r.origin.file <|> line.file).getD "<source>",src) ∈ texts := by
    cases at_ : r.origin.file <;> simpa [at_] using file
  refine ⟨rfl,Nat.zero_lt_succ _,src,raw,path,field,?_⟩
  rcases role with h|h
  · exact .inl ⟨h, fun hi => h.bound hi⟩
  · exact .inr ⟨h,fun hi => h.column hi⟩

end Authorship

end ViveProofs.Parser.Family
