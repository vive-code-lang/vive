-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Fragments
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

open Vive.Surface.Frame.FamilyFragment (captured indentation bindingHead captureInputs)

private abbrev argumentSite (r : ExpandedRow) (u : DeclarationFamily.Use) : ExpandedRow :=
  {r with origin.privateRoots := u.privateRoots}

/-- An initializer inherits the source of its caller. Record the initializer’s
    new edits before the existing row's map, in replay order. -/
inductive Printed (base : ExpandedRow) : ExpandedRow → List Replacement → Prop
  | same : Printed base base []
  | group (prev : Printed base r edits) (change : Fragment.Adapted r s delta) : Printed base s (delta ++ edits)
  | argument (prev : Printed base r edits) (u : DeclarationFamily.Use) (v) :
      Printed base (captured (argumentSite r u) (captureInputs u) v)
        ((captured (argumentSite r u) (captureInputs u) v).origin.changes.take (if v.supplied?.isSome then 3 else 2) ++ edits)

theorem Printed.locations (h : Printed r s edits) :
    s.origin.file = r.origin.file ∧ s.origin.number = r.origin.number ∧ s.origin.changes = edits ++ r.origin.changes := by
  induction h with
  | same => simp
  | group _ change ih =>
    rw [change.origin.1,change.origin.2.1,change.origin.2.2,ih.1,ih.2.1,ih.2.2,List.append_assoc]
    exact ⟨rfl,rfl,rfl⟩
  | argument _ n v ih =>
    cases e : v.supplied? <;> simp [captured,argumentSite,e,ExpandedRow.replace,ih.1,ih.2.1,ih.2.2]

private theorem takeLen (s : String) (n : Nat) : (s.take n).length = min n s.length := by
  change (s.take n).toList.length = min n s.toList.length
  rw [Lines.take_eq,List.length_take]

private theorem dropLen (s : String) (n : Nat) : (s.drop n).length = s.length - n := by
  change (s.drop n).data.length = s.data.length-n
  rw [Text.drop_eq,List.length_drop]

private theorem offsets (width left pad inserted n k : Nat) (fit : pad ≤ left) (live : left+n ≤ width) :
    (⟨pad,left-pad,inserted⟩ : Replacement).original
      ((⟨pad+inserted+n,width-left-n,0⟩ : Replacement).original (pad+inserted+n+k)) = width+k := by
  unfold Replacement.original
  dsimp only
  split <;> split <;> try split <;> try split
  all_goals omega

private theorem expandedOffsets (width left pad inserted n count k : Nat) (fit : pad ≤ left) (live : left+n ≤ width) :
    (⟨pad,left-pad,inserted⟩ : Replacement).original
      ((⟨pad+inserted,n,count⟩ : Replacement).original
        ((⟨pad+inserted+count,width-left-n,0⟩ : Replacement).original (pad+inserted+count+k))) = width+k := by
  have after_ (p m n i : Nat) (end_ : p+n ≤ i) : (⟨p,m,n⟩ : Replacement).original i = i-n+m := by
    simp only [Replacement.original]; split <;> try split
    all_goals omega
  rw [after_ (pad+inserted+count),after_ (pad+inserted),after_ pad]
  all_goals omega

private theorem capturedEnd (r : ExpandedRow) env v (k : Nat) :
    let s := captured r env v
    s.origin.column (s.text.length+k+1) = r.origin.column (r.text.length+k+1) := by
  let before := r.text.take v.start
  let pad := indentation {r with text:=before}
  let rhs := (r.text.drop v.start).take (v.stop-v.start)
  have fit : pad.length ≤ before.length := by
    have split := congrArg String.length (Lines.indentation_trimLeft {r with text:=before})
    rw [String.length_append] at split
    change pad.length + before.trimLeft.length = before.length at split
    omega
  have live : before.length + rhs.length ≤ r.text.length := by
    simp only [before,rhs,takeLen,dropLen]; omega
  dsimp only [captured]
  simp only [Vive.Surface.Frame.sourceSlice,Text.window_eq]
  cases v.supplied? with
  | none =>
    have pos := offsets r.text.length before.length pad.length (bindingHead (env.bindings.getD v.formal "") env v).1.length rhs.length k fit live
    dsimp only [ExpandedRow.replace,RowOrigin.column,List.foldl_cons]
    simp only [String.length_append,String.length_empty,Nat.add_zero,Nat.add_sub_cancel,List.foldl_cons]
    rw [pos]
  | some pair =>
    obtain ⟨text,roles⟩ := pair
    have pos := expandedOffsets r.text.length before.length pad.length (bindingHead (env.bindings.getD v.formal "") env v).1.length
      rhs.length text.length k fit live
    dsimp only [ExpandedRow.replace,RowOrigin.column,List.foldl_cons]
    simp only [String.length_append,String.length_empty,Nat.add_zero,Nat.add_sub_cancel,List.foldl_cons]
    rw [pos]

private theorem groupEnd (h : Fragment.Adapted r s edits) (k : Nat) :
    s.origin.column (s.text.length+k+1) = r.origin.column (r.text.length+k+1) := by
  have after (before add width : Nat) (valid : before ≤ width) :
      (⟨before,width-before,add⟩ : Replacement).original (before+add+k) = width+k := by
    unfold Replacement.original
    dsimp only
    split <;> first | omega | split <;> omega
  cases h with
  | same => rfl
  | joined n tail =>
    have fits : (r.text.take n).length ≤ r.text.length := by
      change (r.text.take n).toList.length ≤ r.text.toList.length
      rw [Lines.take_eq,List.length_take]; exact Nat.min_le_right ..
    dsimp only [Vive.Surface.Frame.FamilyFragment.Invocation.replaceTail,ExpandedRow.replace,RowOrigin.column]
    simp only [String.length_append,Nat.add_sub_cancel,List.foldl_cons]
    rw [after _ _ _ fits]
  | consumed =>
    dsimp only [Vive.Surface.Frame.FamilyFragment.Invocation.consumed,ExpandedRow.replace,RowOrigin.column]
    simp only [String.length_append,String.length_empty,Nat.add_sub_cancel,List.foldl_cons]
    have eq := after 0 0 r.text.length (Nat.zero_le _)
    simp only [Nat.sub_zero] at eq
    rw [eq]

theorem Printed.boundary (h : Printed r s edits) (k : Nat) :
    s.origin.column (s.text.length+k+1) = r.origin.column (r.text.length+k+1) := by
  induction h with
  | same => rfl
  | group _ edit ih => exact (groupEnd edit k).trans ih
  | @argument r edits _ u v ih =>
    exact (capturedEnd (argumentSite r u) (captureInputs u) v k).trans ih

def Displayed (texts : Texts) (path : String) (row : ExpandedRow) :=
  ∃ base edits, Original texts path base ∧ Printed base row edits

theorem Original.display (h : Original texts path r) : Displayed texts path r := ⟨r,[],h,.same⟩

def Placed (texts : Texts) (path : String) (row : ExpandedRow) :=
  ∃ leaf width, Displayed texts path leaf ∧ row = align leaf width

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

private theorem alignEnd (r : ExpandedRow) (width k : Nat) :
    (align r width).origin.column ((align r width).text.length+k+1) = r.origin.column (r.text.length+k+1) := by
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
  rw [target,Nat.add_assoc width,aligned_offset,←Nat.add_assoc,←len]

theorem Mapped.alignedBoundary (h : Mapped raw r) (width k : Nat) :
    (align r width).origin.column ((align r width).text.length+k+1) = raw.length+k+1 :=
  (alignEnd _ _ _).trans (h.boundary k)

def Relocated (texts : Texts) (r : ExpandedRow) (line moved : Line) :=
  moved.content = line.content ∧ 0 < moved.column ∧ ∃ src raw,
    (moved.file.getD "<source>",src) ∈ texts ∧ Field src moved.number raw ∧
      ∃ base edits leaf width, Printed base leaf edits ∧ r = align leaf width ∧
        ((Mapped raw base ∧ (line.column ≤ r.text.length+1 → moved.column ≤ raw.length+1)) ∨
          (Generated (line.file.getD "<source>") src base ∧
            moved.column = (leaf.origin.withChanges edits).column (unindent leaf width line.column)))

theorem locate {e : Image} {line : Line} (origin : Placed texts (line.file.getD "<source>") r)
    (site : e.site? line.number = some r.origin) : Relocated texts r line (e.locate line) := by
  obtain ⟨leaf,width,⟨base,es,⟨src,raw,file,field,role⟩,shown⟩,rfl⟩ := origin
  obtain ⟨name,num,col⟩ := aligned leaf width line.column
  obtain ⟨home,number,history⟩ := shown.locations
  rw [Image.locate,site]
  have path : (((align leaf width).origin.file <|> line.file).getD "<source>",src) ∈ texts := by
    rw [name,home]
    cases at_ : base.origin.file <;> simpa [at_] using file
  refine ⟨rfl,Nat.zero_lt_succ _,src,raw,path,by simpa only [Vive.Surface.Frame.locateLine,num,number] using field,base,es,leaf,width,shown,rfl,?_⟩
  rcases role with h|h
  · refine .inl ⟨h,fun hi => ?_⟩
    rw [←h.boundary 0,←shown.boundary 0,←alignEnd leaf width 0]
    exact ordered _ hi
  · refine .inr ⟨h,col.trans ?_⟩
    simp [RowOrigin.column,history,changes h]

end Authorship

end ViveProofs.Parser.Family
