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

theorem literal (h : Literal tuple n s xs t) (positive : 0 < n) (input : Stream s) :
    ∀ vs ∈ xs.toList, Written vs.toList := by
  have rows := h.2
  split at rows
  · simp [rows.1]
  · exact seq rows positive input.advance

theorem counted (h : Counted n s rows t) : ∀ vs ∈ rows.toList, Written vs.toList := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ := h
  intro vs hv
  simp only [Frame.Family.indicesTo,Array.toList_map,List.mem_map] at hv
  obtain ⟨i,_,rfl⟩ := hv
  simpa [Written] using number i

theorem header (h : Header none s f t) (input : Stream s) : ∀ vs ∈ f.rows.toList, Written vs.toList := by
  have num := h.names.2
  obtain ⟨_,_,_,u,v,mark,params,_,table⟩ := h
  rcases table with limit | ⟨_,lit|⟨_,impossible,_⟩⟩
  · exact counted limit
  · exact literal lit num ((input.advance.advance.span mark.span).span params.span.1).advance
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
