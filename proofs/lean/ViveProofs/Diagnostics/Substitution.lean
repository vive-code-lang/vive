-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Substitution.Columns
import Vive.Surface.Frame.Family

/-! VC-018. Instantiating a declaration family or a nested statement
    fragment emits a row with a sparse location map. Identify the
    authored span behind any column, including substituted names. -/
namespace ViveProofs.Diagnostics.Substitution
open Vive.Surface.Frame Vive.Surface.Frame.Substitution ViveProofs.Text

private theorem drop_eq (s : String) (n : Nat) : (s.drop n).data = s.data.drop n := by
  have suffix : Suffix s (width (s.data.take n)) (s.data.drop n ++ []) := by
    exact ⟨s.data.take n,by simp,rfl⟩
  have stop : s.endPos = ⟨width (s.data.take n) + width (s.data.drop n)⟩ := by
    apply String.Pos.ext
    simpa [String.endPos] using suffix.size
  have start : 0 + s.toSubstring.nextn n ⟨0⟩ = (⟨width (s.data.take n)⟩ : String.Pos) := by
    rw [(Suffix.start s).taken]; apply String.Pos.ext
    simp
  change (s.extract (0 + s.toSubstring.nextn n ⟨0⟩) s.endPos).data = _
  rw [start,stop,suffix.extract]

def body (env : Bindings) (xs : Chars) :=
  if (String.mk xs).trimLeft.startsWith "|" then [Segment.mk xs none]
  else parts env xs

def plan (text : String) (indent : Nat) (env : Bindings) (pad : String) :=
  Segment.mk (text.data.take indent) (some pad) :: body env (text.data.drop indent)

theorem originals (text : String) (indent : Nat) (env : Bindings) (pad : String) :
    (plan text indent env pad).flatMap Segment.original = text.data := by
  simp only [plan,body,List.flatMap_cons]
  split <;> simp [parts_source]

theorem binding (member : seg ∈ body env text) (inserted : seg.value? = some v) :
    ∃ name : String, env[name]? = some v ∧
      (seg.original = name.data ∨ seg.original = '{'::name.data ++ ['}']) := by
  unfold body at member
  split at member
  · simp at member
    subst seg
    contradiction
  · exact parts_symbol _ _ member inserted

/-- Evaluate the actual expansion as a series of literal copies or
    substitutions. The first span accounts for changing the indentation. -/
theorem instantiate_eq (seed : RowOrigin) (text : String) (indent : Nat) (env : Bindings) (pad : String) :
    instantiate seed text indent env pad = (plan text indent env pad).foldl emit ⟨"",seed⟩ := by
  have rest : text.drop indent = String.mk (text.data.drop indent) := String.ext (drop_eq text indent)
  have removed : text.length - (text.drop indent).length = (text.data.take indent).length := by
    change text.data.length - (text.drop indent).data.length = _
    rw [drop_eq,List.length_drop,List.length_take]
    omega
  simp only [instantiate,removed,plan,body,List.foldl_cons]
  rw [rest]
  split
  · rfl
  · exact scan_eq _ _ _

theorem output (seed : RowOrigin) (text : String) (indent : Nat) (env : Bindings) (pad : String) :
    (instantiate seed text indent env pad).text.data = (plan text indent env pad).flatMap Segment.output := by
  simp [instantiate_eq,fold_text]

theorem origin (seed : RowOrigin) (text : String) (indent : Nat) (env : Bindings) (pad : String) :
    (instantiate seed text indent env pad).origin.file = seed.file ∧
    (instantiate seed text indent env pad).origin.number = seed.number := by
  rw [instantiate_eq]
  exact fold_file _ _

/-- Columns inside an inserted value point to the start of its bound
    token. Other columns keep their position within the literal span. -/
theorem span (clean : seed.changes = []) (at_ : plan text indent env pad = before ++ seg::later)
    (bound : pos < seg.output.length) :
    (instantiate seed text indent env pad).origin.column ((before.flatMap Segment.output).length + pos + 1) =
      (before.flatMap Segment.original).length + (if seg.value?.isSome then 0 else pos) + 1 := by
  rw [instantiate_eq,fold_column,at_,inside _ _ _ _ bound]
  simp [RowOrigin.column,clean]

/-- End-of-line and later sentinel offsets retain their distance from
    the end of the authored line. -/
theorem lineEnd (clean : seed.changes = []) (past : Nat) :
    let row := instantiate seed text indent env pad
    row.origin.column (row.text.length + past + 1) = text.length + past + 1 := by
  dsimp only
  have length : (instantiate seed text indent env pad).text.length =
      ((plan text indent env pad).flatMap Segment.output).length := congrArg List.length (output ..)
  rw [length,instantiate_eq,fold_column,after,originals]
  simp [RowOrigin.column,clean,String.length]

private theorem split_at (xs : List Segment) (pos : Nat) (inRow : pos < (xs.flatMap Segment.output).length) :
    ∃ before seg later k, xs = before ++ seg :: later ∧ k < seg.output.length ∧
      pos = (before.flatMap Segment.output).length + k := by
  induction xs generalizing pos with
  | nil => simp at inRow
  | cons h t ih =>
    by_cases hit : pos < h.output.length
    · exact ⟨[],h,t,pos,rfl,hit,by simp⟩
    have rest : pos - h.output.length < (t.flatMap Segment.output).length := by
      simp only [List.flatMap_cons,List.length_append] at inRow
      omega
    obtain ⟨before,seg,later,k,decomp,inside,offset⟩ := ih _ rest
    exact ⟨h::before,seg,later,k,by simp only [List.cons_append,decomp],inside,by simp only [List.flatMap_cons,List.length_append]; omega⟩

/-- Each emitted character belongs to an identifiable token of the
    authored row. Give the full source/target partition and its exact
    reported column. The initial segment accounts for indentation. -/
theorem situated (clean : seed.changes = [])
    (inRow : pos < (instantiate seed text indent env pad).text.length) :
    ∃ before seg later k, plan text indent env pad = before ++ seg :: later ∧ k < seg.output.length ∧
      pos = (before.flatMap Segment.output).length + k ∧
      text.data = before.flatMap Segment.original ++ seg.original ++ later.flatMap Segment.original ∧
      (instantiate seed text indent env pad).origin.column (pos+1) =
        (before.flatMap Segment.original).length + (if seg.value?.isSome then 0 else k) + 1 := by
  change pos < (instantiate seed text indent env pad).text.data.length at inRow
  rw [output] at inRow
  obtain ⟨before,seg,later,k,decomp,inside,eq⟩ := split_at _ _ inRow
  refine ⟨before,seg,later,k,decomp,inside,eq,?_,?_⟩
  · rw [←originals text indent env pad,decomp]; simp
  · rw [eq]; exact span clean decomp inside

theorem family (d : DeclarationFamily) (j : Nat) (env : Bindings) (pad : String) :
    (d.row j env pad).origin.file = some d.file ∧ (d.row j env pad).origin.number = d.firstLine + j := by
  unfold DeclarationFamily.row
  exact origin {number := d.firstLine+j,file := some d.file} d.body[j]! d.indent env pad

end ViveProofs.Diagnostics.Substitution
