-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.Expansion
import ViveProofs.Parser.Family.Lines.Composed
import ViveProofs.Parser.Family.Lines.Staged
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

def Clean (s : Vive.Surface.Frame.FamilyPass.State) := OutputRows s.output.rows.toList ∧ Projection.Books s.books.codes

theorem step (h : Pass.Step path lines masked fs state ev final_) (input : Written lines.toList) (defs : Providers fs) (ok : Clean state) :
    OutputRows ev.rows := by
  cases h with
  | hidden _ | literal _ _ _ => exact copied input _
  | project _ made => exact (Projection.file (Parser.Family.Projection.expanded made) input ok.1 ok.2).1
  | assembly _ _ index emits =>
    exact leafRows emits input (by intro k v hit; simp at hit) (Projection.advance ok.1 ok.2 index)
  | definition _ _ => simp [OutputRows]
  | lookup _ exp =>
    have plain := lookup exp (namedMacro (catalogWords (input.at_ state.pos)))
    intro r m
    obtain ⟨s,pick,rfl⟩ := List.mem_map.mp m
    exact plain s pick
  | repeated _ call _ index emit _ => exact repeated call defs (Projection.advance ok.1 ok.2 index) emit
  | instance_ _ call _ emit _ => exact named call defs emit
  | @iteration _ f _ _ _ index family part built =>
    have books := Projection.advance ok.1 ok.2 index
    have empty : Environment {} := by intro k v eq; simp at eq
    have values : ∀ v ∈ f.rows.toList, Written v.toList := by
      unfold Pass.Iteration at family
      split at family
      · simp [family,Vive.Surface.Frame.FamilyOutput.once,Written]
      · exact Projection.selected family books empty
    dsimp only
    rw [(Output.switch_flow ..).1,Pass.enclose_rows]
    have content := composed built.1 defs books ⟨body input part,empty,indexedRows values⟩
    apply OutputRows.append _ (marks _ _ _)
    split
    · exact ((copied input _).append content).append (dedent _)
    · exact content
  | selection _ src _ emit _ => exact (selection src input emit).append (marks _ _ _)
  | instances _ src _ index made =>
    dsimp only
    rw [(Output.switch_flow ..).1]
    exact (instances src input defs (Projection.advance ok.1 ok.2 index) made.1).append (marks _ _ _)

private theorem forward (h : Pass.Step path lines mask fs s e t) (input : Written lines.toList)
    (defs : Providers fs) (old : Clean s) : Clean t := by
  refine ⟨?_,?_⟩
  · rw [h.written]; exact old.1.append (step h input defs old)
  cases h with
  | project _ made => exact (Projection.file (Parser.Family.Projection.expanded made) input old.1 old.2).2
  | assembly _ _ index _ | iteration _ index _ _ _ | instances _ _ _ index _ | repeated _ _ _ index _ _ => exact Projection.advance old.1 old.2 index
  | _ => exact old.2

private theorem walk (h : Pass.Walk path lines mask fs s events t) (input : Written lines.toList)
    (defs : Providers fs) (old : Clean s) : Clean t := by
  induction h with
  | here => exact old
  | next _ one _ ih => exact ih (forward one input defs old)

theorem Clean.collections (h : Clean s) (path : String) : Projection.Available (s.collections path) := by
  intro codes hit
  change (s.books.advance path s.output.rows).map (·.codes) = .ok codes at hit
  cases eq : s.books.advance path s.output.rows with
  | error => rw [eq] at hit; cases hit
  | ok index =>
    rw [eq] at hit; cases hit
    exact Projection.advance h.1 h.2 eq

def Prepared (p : Vive.Surface.Frame.FamilyPass.Prepared) := Providers p.families ∧ Projection.Available p.books

theorem pass (h : Pass.Record path text deps p codes) (imports : Providers deps)
    (books : Projection.Books codes := by exact Projection.init) :
    OutputRows p.rows.toList ∧ Prepared p := by
  obtain ⟨_,events,_,read⟩ := h
  have defs := layers read.scope imports
  have clean := walk read.walk (resolved read.input) defs ⟨by simp [OutputRows],books⟩
  refine ⟨?_,defs,?_⟩
  · rw [read.emitted]; exact clean.1
  · rw [read.collections]; exact clean.collections path

end Lines

end ViveProofs.Parser.Family
