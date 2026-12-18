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

theorem ordinary (row_ : Single row) (pad_ : Single pad) (bindings : Environment env) :
    '\n' ∉ (plan row indent env pad seed digits).flatMap Segment.output := by
  have inserted : Inserted (plan row indent env pad seed digits) := by
    intro seg mem v val
    rcases List.mem_cons.mp mem with rfl | in_
    · cases Option.some.inj val; exact pad_
    · exact displayed bindings (binding in_ val)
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
      exact interpolated bindings bound.1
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

private theorem emittedRow (h : Assembly.Outcome path origin row indent env pad digits (.ok out))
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

theorem substituted (h : Assembly.Issued delay path origin row indent env pad worker? (.ok out))
    (row_ : Single row) (pad_ : Single pad) (bindings : Environment env) : Single out.text := by
  cases h with
  | @valid raw notes plan _ =>
    have single := emittedRow (Assembly.expandLine_iff.mp (Assembly.rendered_iff.mpr plan)) row_ pad_ bindings
    cases notes <;> exact single

end Lines

end ViveProofs.Parser.Family
