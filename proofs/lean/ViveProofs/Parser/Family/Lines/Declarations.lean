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

def Clean (s : Vive.Surface.Frame.FamilyPass.State) := OutputRows s.output.toList ∧ Projection.Books s.books.codes

private theorem iterated (h : Pass.Iteration path lines mask s b (some index)) (input : Written lines.toList)
    (defs : Providers fs) (ok : Clean s) (made : Composed.Plan index.codes path fs mask b rows) :
    OutputRows rows ∧ Projection.Books index.codes := by
  have empty : Environment {} := by intro k v eq; simp at eq
  unfold Pass.Iteration at h
  split at h
  · obtain ⟨_,read,_,part,eq⟩ := h; cases eq
    have books := Projection.advance ok.1 ok.2 read
    refine ⟨composed made defs books ⟨body input part,empty,indexedRows ?_⟩,books⟩
    simp [Vive.Surface.Frame.FamilyOutput.once,Written]
  obtain ⟨_,_,capture,fields,_,heading,h⟩ := h
  split at h
  · obtain ⟨_,read,f,sel,_,part,eq⟩ := h; cases eq
    have books := Projection.advance ok.1 ok.2 read
    obtain ⟨_,⟨_,source,made_⟩,_⟩ := sel
    have values : ∀ vs ∈ f.rows.toList, Written vs.toList := by
      rw [made_.value.2]
      apply positions fields
      rcases source.kind with limit | lit | ⟨_,same,name⟩
      · exact counted limit
      · have clean := (stream capture.2.1).span heading.span
        obtain ⟨_,_,_,head,_⟩ := heading
        exact literal lit head.fields clean
      · cases same; exact Projection.byName name books
    exact ⟨composed made defs books ⟨body input part,empty,indexedRows values⟩,books⟩
  have books := Projection.advance ok.1 ok.2 h.2.2
  exact ⟨instances h.1 input defs books made,books⟩

theorem step (h : Pass.Step path lines masked fs state ev final_) (input : Written lines.toList) (defs : Providers fs) (ok : Clean state) :
    OutputRows ev.rows := by
  cases h with
  | hidden _ | literal _ _ _ => exact copied input _
  | project _ made => exact (Projection.file (Parser.Family.Projection.expanded made) input ok.1 ok.2).1
  | assembly _ _ index emits =>
    exact leafRows emits input (by intro k v hit; simp at hit) (Projection.advance ok.1 ok.2 index)
  | definition _ _ => simp [OutputRows]
  | lookup _ exp =>
    have plain := lookup exp (namedMacro (catalogTokens (input.at_ state.pos)))
    intro r m
    obtain ⟨s,pick,rfl⟩ := List.mem_map.mp m
    exact plain s pick
  | repeated _ call _ index emit _ => exact repeated call defs (Projection.advance ok.1 ok.2 index) emit
  | instance_ _ call _ emit _ => exact named call defs emit
  | selection _ src emit _ => exact selection src.flat input emit
  | instances _ src made =>
    dsimp only
    rw [Pass.enclose_rows]
    have content := (iterated src input defs ok made).1
    split
    · exact ((copied input _).append content).append (dedent _)
    · exact content

private theorem forward (h : Pass.Step path lines mask fs s e t) (input : Written lines.toList)
    (defs : Providers fs) (old : Clean s) : Clean t := by
  refine ⟨?_,?_⟩
  · rw [h.written]; exact old.1.append (step h input defs old)
  cases h with
  | project _ made => exact (Projection.file (Parser.Family.Projection.expanded made) input old.1 old.2).2
  | instances _ src made => exact (iterated src input defs old made).2
  | assembly _ _ index _ | repeated _ _ _ index _ _ => exact Projection.advance old.1 old.2 index
  | _ => exact old.2

private theorem walk (h : Pass.Walk path lines mask fs s events t) (input : Written lines.toList)
    (defs : Providers fs) (old : Clean s) : Clean t := by
  induction h with
  | here => exact old
  | next _ one _ ih => exact ih (forward one input defs old)

theorem Clean.collections (h : Clean s) (path : String) : Projection.Available (s.collections path) := by
  intro codes hit
  change (s.books.advance path s.output).map (·.codes) = .ok codes at hit
  cases eq : s.books.advance path s.output with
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
