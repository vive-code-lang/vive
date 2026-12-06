-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Table

/-! Exact syntax and cursor boundary of a static family selection.
    Bound names are distinct, every row has the same
    width, and named groups preserve code declaration order. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def Header (scope : Option Frame.Family.Scope) (s : Cursor) (f : Frame.Family) (t : Cursor) (splice := false) :=
  (token s).text = "static" ∧ (token (advance s)).text = (if splice then "expand" else "for") ∧
    ∃ tuple u v, Probe true "(" (advance (advance s)) tuple u ∧
      Parameters tuple u f.names.toList v scope.isSome true ∧ (token v).text = "in" ∧
      Table scope tuple f.names.size (advance v) f.rows t

theorem header_iff : Reads (Frame.familyHeader scope splice) s f t ↔ Header scope s f t splice := by
  cases f
  have op : ∀ {a b c}, Reads (accept "(") a b c ↔ Probe true "(" a b c := by
    intro a b c; exact probe_iff (enabled:=true)
  simp only [Frame.familyHeader,reads_bind,reads_expect,op,parameters_iff,table_iff,
    reads_pure,Frame.Family.mk.injEq,Header,and_assoc,exists_and_left,exists_eq_left']
  constructor
  · rintro ⟨start,loop,_,_,tuple,u,op,ns,v,p,foreach,_,rows,end_,table,rfl,rfl,rfl⟩
    exact ⟨start,loop,tuple,u,op,v,p,foreach,table⟩
  · rintro ⟨start,loop,tuple,u,op,v,p,foreach,table⟩
    exact ⟨start,loop,(),(),tuple,u,op,_,v,p,foreach,(),_,t,table,rfl,rfl,rfl⟩

theorem Header.names (h : Header scope s f t splice) : (f.names.toList.filter (· != "_")).Nodup ∧ 0 < f.names.size := by
  obtain ⟨_,_,_,_,_,_,p,_⟩ := h
  exact ⟨p.distinct,List.length_pos_iff.mpr p.nonempty⟩

theorem Header.width (h : Header scope s f t splice) (present : row ∈ f.rows.toList) : row.size = f.names.size := by
  obtain ⟨_,_,tuple,_,_,_,p,_,tb⟩ := h
  refine tb.width ?_ present
  rintro rfl
  exact congrArg List.length p.single.1

theorem Header.span (h : Header scope s f t splice) : Span s t ∧ s.pos + 5 ≤ t.pos := by
  have positive := h.names.2
  obtain ⟨_,_,_,u,v,op,p,_,tb⟩ := h
  obtain ⟨table,lt⟩ := tb.span positive
  have params := p.span
  have probed := op.span
  refine ⟨(Span.advance.trans .advance).trans (probed.trans (params.1.trans (Span.advance.trans table))),?_⟩
  have inc := params.2
  have earlier := probed.2
  change v.pos+1 < t.pos at lt
  change s.pos+1+1 ≤ u.pos at earlier
  omega

end ViveProofs.Parser.Family
