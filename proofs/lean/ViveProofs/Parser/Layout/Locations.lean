-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Updates

/-! Sites at the output of the whole body reader. A generated token's
    line and ordinal belong to an input token. Its column can move
    toward the containing scope when a static branch is instantiated.
    Inline bodies trace through the implicit return to the header's
    authored expression. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface

def SourceSite (raw : List Token) (at_ : Site) :=
  ∃ t ∈ raw, at_.line = t.line ∧ at_.ordinal = t.ordinal ∧ at_.column ≤ t.column

private theorem nonempty (term : EndMarker ts) : 0 < ts.size := by
  by_cases pos : 0 < ts.size
  · exact pos
  · have end_ := Array.getElem?_eq_none (xs:=ts) (show ts.size ≤ ts.size-1 by omega)
    simp [EndMarker,Array.back?,end_] at term

theorem Prepared.locations (h : Prepared path codes names raw result inputs) (end_ : EndMarker raw) :
    Sites (SourceSite raw.toList) result.tokens.toList := by
  obtain ⟨expanded,trace,marker,braced⟩ := h.sites
  have term : EndMarker expanded := by unfold EndMarker; rw [marker]; exact end_
  refine braced.sites (nonempty term) ?_
  intro t occurs
  obtain ⟨u,source,loc⟩ := trace t occurs
  exact ⟨u,source,loc.line,loc.ordinal,loc.column⟩

private theorem fromSites (initial : Sites (Sites.From xs) ys) (trace : Sites (SourceSite ys) zs) :
    Sites (SourceSite xs) zs := by
  intro t mem
  obtain ⟨u,src,line,ord,col⟩ := trace t mem
  obtain ⟨v,loc,eq⟩ := initial u src
  exact ⟨v,loc,eq.symm ▸ line,eq.symm ▸ ord,eq.symm ▸ col⟩

private theorem inline_row (h : Frame.Logical.Header) (ne : h.expression.isEmpty ≠ true) :
    Sites (Sites.From h.expression.toList) (inlineBody h) := by
  have all := Sites.original h.expression.toList
  have exists_ : h.expression.size ≠ 0 := mt Array.isEmpty_iff_size_eq_zero.mpr ne
  have mark := all.item (ts:=h.expression) (i:=0) (by omega)
  unfold inlineBody
  dsimp only
  split <;> simp [all,mark]

theorem Body.physical_sites (trace : Body h path source firstLine codes sites tokens) (physical : h.expression.isEmpty = true) :
    ∃ scanned, Grammar.Lexer.Scan true path (.atPosition firstLine 1) source.toList (.ok scanned) ∧
      Sites (SourceSite scanned) tokens.tokens.toList := by
  obtain ⟨raw,input,prepared⟩ := trace
  have locations := prepared.locations input.marker
  cases input with
  | physical _ ts scan marked =>
    refine ⟨ts.toList,scan,fromSites (Marks.locations (sites:=sites) (defer:=true)) ?_⟩
    intro t mem
    obtain ⟨u,src,line,ord,col⟩ := locations t mem
    obtain ⟨v,loc,same⟩ := marked.sites.1 u src
    exact ⟨v,loc,line.trans same.line,ord.trans same.ordinal,Nat.le_trans col same.column⟩
  | inline ne => contradiction

theorem Body.inline_sites (trace : Body h path source firstLine codes sites tokens) (ne : h.expression.isEmpty ≠ true) :
    Sites (SourceSite h.expression.toList) tokens.tokens.toList := by
  obtain ⟨raw,input,prepared⟩ := trace
  have locations := prepared.locations input.marker
  cases input with
  | physical empty => contradiction
  | inline => exact fromSites (inline_row h ne) locations

end ViveProofs.Parser.Layout
