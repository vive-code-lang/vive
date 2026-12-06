-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.Bindings
import ViveProofs.Parser.Layout.Template.Reader

/-! A projected table reads literal or named values after
    interpolation of its header. Rejoining placeholder tokens
    preserves their characters and binding preserves LF freedom. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Source (Line)
namespace Projection
open Vive.Surface (Token)
open Vive.Surface.Frame (rowTemplate)
open Vive.Surface.Frame.Substitution (text)
open Diagnostics.Substitution (text_eq parts parts_source parts_symbol)
open Parser.Layout.Template (letters preserved)
open Parser.Family.Projection (Selected)

private theorem substituted_text (clean : Single s) (scope : Environment env) : Single (text s env) := by
  rw [text_eq]
  have terms : Inserted (parts env s.toList) := by
    intro p mem v eq
    obtain ⟨_,hit,_⟩ := parts_symbol _ _ mem eq
    exact scope _ _ hit
  exact terms.output (by rw [parts_source]; exact clean)

private theorem whole {ts : Array Token} (all_ : ∀ x ∈ ts.toList, Single x.text) : Stream {path,tokens:=ts} := by
  constructor
  intro t eq
  change t.tokens = ts at eq
  unfold token
  rw [eq]
  cases hit : ts[t.pos+0]? with
  | some x => exact all_ x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit))
  | none =>
    change Single ts[ts.size-1]!.text
    by_cases bound : ts.size-1 < ts.size
    · rw [getElem!_pos ts _ bound]; exact all_ _ (Array.mem_toList_iff.mpr (Array.getElem_mem bound))
    · rw [getElem!_neg ts _ bound]; exact (by decide : Single "")

private theorem rejoined (scan : Vive.Surface.lexFrame p src n = .ok ts) : ∀ x ∈ (rowTemplate ts).toList, Single x.text := by
  intro x mem lf
  have raw : '\n' ∈ letters (rowTemplate ts).toList := List.mem_flatMap.mpr ⟨x,mem,lf⟩
  rw [preserved] at raw
  obtain ⟨t,idx,bad⟩ := List.mem_flatMap.mp raw
  rcases Grammar.Lexer.lexMixed_member scan idx with done | real
  · rw [done] at bad; exact (by decide : Single "<eof>") bad
  · exact real.line _ bad rfl

private theorem named_header (h : Header (some { codes }) s f t) (books : Books codes) (input : Stream s) :
    ∀ vs ∈ f.rows.toList, Written vs.toList := by
  have arity := h.names.2
  obtain ⟨_,_,_,_,_,mark,params,_,tab⟩ := h
  rcases tab with limit | ⟨_,lit | ⟨_,same,sel⟩⟩
  · exact counted limit
  · exact literal lit arity ((input.advance.advance.span mark.span).span params.span.1).advance
  · cases same; exact byName sel books

theorem selected (h : Selected codes path r env f) (books : Books codes) (bounds : Environment env) :
    ∀ vs ∈ f.rows.toList, Written vs.toList := by
  obtain ⟨ts,_,scan,header_,_⟩ := h
  apply named_header header_ books
  apply whole
  rw [Array.toList_map]
  intro x m
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp m
  have clean := rejoined scan t mem
  split
  · exact substituted_text clean bounds
  · exact clean

end Projection

end Lines

end ViveProofs.Parser.Family
