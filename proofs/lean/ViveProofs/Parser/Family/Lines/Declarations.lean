-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Lookup
import ViveProofs.Parser.Family.Lines.Composed
import ViveProofs.Parser.Family.Pass.Document

/-! The declaration pass emits only LF-free rows, whether they
    originate in an authored line, a lookup or a family instance. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines

private theorem copied {lines : Array String} (src : Written lines.toList) (i : Nat) : OutputRows [Pass.copy lines i] := by
  intro r hit
  rw [List.mem_singleton.mp hit]
  exact src.at_ i

theorem step (h : Pass.Step path lines masked fs state ev final_) (input : Written lines.toList) (defs : Providers fs) :
    OutputRows ev.rows := by
  cases h with
  | hidden _ | literal _ _ => exact copied input _
  | definition _ _ => simp [OutputRows]
  | lookup _ exp =>
    have plain := lookup exp (words (input.at_ state.pos))
    intro r m
    obtain ⟨s,pick,rfl⟩ := List.mem_map.mp m
    exact plain s pick
  | instance_ _ call emit _ => exact named call defs emit
  | selection _ src _ emit _ => exact selection src input emit
  | instances _ src _ made => exact instances src input defs made.1

theorem pass (h : Pass.Record path text deps p) (imports : Providers deps) :
    OutputRows p.rows.toList ∧ Providers p.families := by
  obtain ⟨_,events,_,read⟩ := h
  have defs := layers read.scope imports
  refine ⟨?_,defs⟩
  rw [read.rows]
  intro r mem
  obtain ⟨ev,at_,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,_,one⟩ := read.event at_
  exact step one (resolved read.input) defs r hit

end Lines

end ViveProofs.Parser.Family
