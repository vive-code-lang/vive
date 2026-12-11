-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Values
import ViveProofs.Parser.Family.Block.Read

/-! A top-level static family iterates over the literal rows
    parsed from its possibly multiline table of values. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Surface

theorem row (h : Row tuple n s xs t) (input : Stream s) : Written xs.toList := by
  obtain ⟨_,_,_,req,values,_⟩ := h
  exact cells values (input.span req.span)

private theorem seq (h : Series (Row tuple n) (Separator flag scalar) s xs t)
    (positive : 0 < n) (input : Stream s) : ∀ vs ∈ xs, Written vs.toList := by
  induction h with
  | last item _ => simpa using row item input
  | next item sep _ ih =>
    exact List.forall_mem_cons.mpr ⟨row item input,ih ((input.span (item.span positive).1).span sep.span)⟩

theorem literal (h : Literal n s xs t) (positive : 0 < n) (input : Stream s) :
    ∀ vs ∈ xs.toList, Written vs.toList := by
  have rows := h.2
  split at rows
  · simp [rows.1]
  · exact seq rows positive input.advance

theorem counted (h : Counted n s rows t scope) : ∀ vs ∈ rows.toList, Written vs.toList := by
  obtain ⟨_,lo,_,_,_,_,_,rfl⟩ := h
  intro vs hv
  simp only [Frame.Family.rangeRows,Array.toList_ofFn,List.mem_ofFn] at hv
  obtain ⟨i,rfl⟩ := hv
  simpa [Written] using number (lo+i.val)

theorem positions (b : Frame.Family.Binders) (written : ∀ vs ∈ rows.toList, Written vs.toList) :
    ∀ vs ∈ (b.family rows).rows.toList, Written vs.toList := by
  intro vs mem
  obtain ⟨i,live,rfl⟩ := row_position b mem
  have rest := written _ (Array.mem_toList_iff.mpr (Array.getElem_mem live))
  split
  · simpa [Written] using And.intro (number i) rest
  · exact rest

theorem header (h : Header none s f t) (input : Stream s) : ∀ vs ∈ f.rows.toList, Written vs.toList := by
  obtain ⟨_,_,b,_,_,head,_,table,rfl⟩ := h
  apply positions b
  rcases table with limit | ⟨_,lit|⟨_,impossible,_⟩⟩
  · exact counted limit
  · exact literal lit head.fields (input.advance.advance.span head.span.1).advance
  · contradiction

theorem block (h : Block path lines first b) : ∀ vs ∈ b.family.rows.toList, Written vs.toList := by
  obtain ⟨_,capture,⟨_,value,_⟩,_⟩ := h
  apply header value
  generalize b.body.first = pos at capture
  cases capture with
  | single scan _ => exact stream scan
  | table _ _ _ _ scan => exact stream scan

end Lines

end ViveProofs.Parser.Family
