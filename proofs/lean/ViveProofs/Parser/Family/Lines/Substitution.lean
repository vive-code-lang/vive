-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Bindings
import ViveProofs.Parser.Family.Assembly.LiteralRow

/-! A substitution copies characters from its source or inserts
    a value from its positional environment. The same invariant
    holds for explicit parameter holes in marked assembly. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Diagnostics.Substitution (Segment plan emit originals binding fold_text)
open Assembly (spaces mark initial)

def Inserted (ps : List Segment) := ∀ p ∈ ps, ∀ v, p.value? = some v → Single v

theorem Inserted.output (h : Inserted ps) (src : '\n' ∉ ps.flatMap Segment.original) :
    '\n' ∉ ps.flatMap Segment.output := by
  intro found
  obtain ⟨seg,hit,where_⟩ := List.mem_flatMap.mp found
  unfold Segment.output at where_
  cases state : seg.value? <;> rw [state] at where_
  · exact src (List.mem_flatMap.mpr ⟨seg,hit,where_⟩)
  · exact h _ hit _ state where_

theorem ordinary (row_ : Single row) (pad_ : Single pad) (bindings : Environment env) :
    '\n' ∉ (plan row indent env pad).flatMap Segment.output := by
  have inserted : Inserted (plan row indent env pad) := by
    intro seg mem v val
    rcases List.mem_cons.mp mem with rfl | in_
    · cases Option.some.inj val; exact pad_
    · obtain ⟨name,hit,_⟩ := binding in_ val
      exact bindings name v hit
  apply inserted.output
  rw [originals]
  exact row_

private theorem assembled (h : Assembly.Parts staged path line env col raw (.ok ps))
    (src : '\n' ∉ raw) (bindings : Environment env) : '\n' ∉ ps.flatMap Segment.output := by
  obtain ⟨source,each⟩ := h.source
  have ins : Inserted ps := by
    intro p mem v val
    cases each p mem with
    | raw _ => contradiction
    | replaced _ bound =>
      cases Option.some.inj val
      rcases bound.keys with hit | hit <;> exact bindings _ _ hit
  exact ins.output (source.symm ▸ src)

private theorem joined {ps : List Segment} {r : ExpandedRow} (first : Single r.text) (rest : '\n' ∉ ps.flatMap Segment.output) :
    Single (ps.foldl emit r).text := by
  change '\n' ∉ (ps.foldl emit r).text.data
  rw [fold_text]
  exact fun m => (List.mem_append.mp m).elim first rest

private theorem begin_ (row_ : '\n' ∉ spaces row) (pad_ : Single pad) : Single (initial origin row indent pad).text := by
  have copy : Single (String.mk ((spaces row).drop indent)) := fun m => row_ (List.mem_of_mem_drop m)
  exact (((by decide : Single "").append pad_).append copy).append (by decide : Single "|")

theorem substitutedLiteral (h : Assembly.LiteralOutcome path origin row indent env pad (.ok out))
    (row_ : Single row) (pad_ : Single pad) (bindings : Environment env) : Single out.text := by
  obtain ⟨xs,ps,rfl⟩ := h.rendered
  rw [List.foldl_cons]
  apply joined
  · exact pad_
  · exact assembled ps (fun a => row_ (List.mem_of_mem_drop a)) bindings

theorem substituted (h : Assembly.Outcome path origin row indent env pad (.ok out))
    (row_ : Single row) (pad_ : Single pad) (bindings : Environment env) : Single out.text := by
  generalize eq : Except.ok out = res at h
  cases h with
  | ordinary _ =>
    cases eq
    exact joined (by decide : Single "") (ordinary row_ pad_ bindings)
  | @assembly raw result payload parts =>
    unfold Single at row_
    rw [payload.source] at row_
    simp only [List.mem_append,not_or] at row_
    cases result with
    | error => contradiction
    | ok segs =>
      cases eq
      exact joined (begin_ row_.1.1 pad_) (assembled parts row_.2 bindings)

end Lines

end ViveProofs.Parser.Family
