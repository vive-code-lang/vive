-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Plan

/-! The column map is the composition of the caller's source map
    and each segment's exact width change. A copied scalar is
    located at its authored column, and every inserted scalar
    points to the start of the replaced span. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (RowOrigin ExpandedRow)
open Diagnostics.Substitution (Segment sourceOffset fold_text fold_column)

namespace Assembly

open Diagnostics.Substitution in
theorem fold_fragment (segs : List Segment) (r : ExpandedRow) :
    (segs.foldl emit r).origin.fragment = r.origin.fragment := by
  induction segs generalizing r with
  | nil => rfl
  | cons s ss ih => rw [List.foldl_cons,ih]; cases h : s.value? <;> simp [emit,h,append,ExpandedRow.replace]

theorem Outcome.fragment (h : Outcome file o row indent env pad digits (.ok out)) :
    out.origin.fragment = o.fragment := by
  generalize ok : Except.ok out = res at h
  cases h with
  | ordinary _ => cases ok; exact fold_fragment _ _
  | @assembly _ result _ _ =>
    cases result with
    | error _ => contradiction
    | ok segs => cases ok; exact fold_fragment _ _

structure Mapping (row : String) (o : RowOrigin) (out : ExpandedRow) (segs : List Segment) : Prop where
  fragment : out.origin.fragment = o.fragment
  source : segs.flatMap Segment.original = row.toList
  output : segs.flatMap Segment.output = out.text.toList
  column : ∀ i, out.origin.column (i+1) = o.column (sourceOffset segs i + 1)

/-- The saved argument scope does not modify any authored column. -/
theorem Mapping.authored (h : Mapping row o out ps) (role := o.role) :
    Mapping row {o with role, caller := {}, privateRoots := .pure {}, instance? := none} out ps :=
  ⟨h.fragment,h.source,h.output,h.column⟩

theorem Rendered.mapping (h : Rendered file o row indent env pad digits out) :
    ∃ segs, (∃ payload, Plan file o row indent env pad digits segs payload) ∧ Mapping row o out segs := by
  obtain ⟨segs,payload,layout,rfl⟩ := h
  exact ⟨segs,⟨payload,layout⟩,fold_fragment _ _,layout.source,(fold_text segs ⟨"",o⟩).symm,fold_column segs o⟩

theorem Issued.mapping (h : Issued delay file o row indent env pad worker? (.ok out)) :
    ∃ segs, (∃ payload, Plan file o row indent env pad (numbered worker?) segs payload) ∧ Mapping row o out segs := by
  cases h with
  | @valid raw notes plan _ =>
    obtain ⟨segs,layout,mapped⟩ := plan.mapping
    refine ⟨segs,layout,?_⟩
    cases notes <;> exact ⟨mapped.fragment,mapped.source,mapped.output,mapped.column⟩

theorem Mapping.locate (h : Mapping row o out segs) (split_ : segs = before ++ cur::after_) (live : pos < cur.output.length) :
    out.origin.column ((before.flatMap Segment.output).length + pos + 1) =
      o.column ((before.flatMap Segment.original).length + (if cur.value?.isSome then 0 else pos) + 1) := by
  rw [h.column,split_,Diagnostics.Substitution.inside _ _ _ _ live]

theorem Mapping.end_ (h : Mapping row o out segs) (past : Nat) :
    out.origin.column (out.text.length + past + 1) = o.column (row.length + past + 1) := by
  have target : out.text.length = (segs.flatMap Segment.output).length := congrArg List.length h.output.symm
  rw [target,h.column,Diagnostics.Substitution.after,h.source]; rfl

end Assembly

end ViveProofs.Parser.Family
