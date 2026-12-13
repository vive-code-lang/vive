-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Declarations
import ViveProofs.Parser.Family.Lines.Fragments
import ViveProofs.Parser.Family.Lines.Packing
import ViveProofs.Parser.Family.Expansion.Address

/-! The physical text and source map describe the same declaration
    and fragment address. The only hypothesis on an external family
    inventory is that each template consists of physical rows. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Source (expandFrame)
open Vive.Source.Rows (all)
open Expansion (Reached)
open Fragment (leaves packed)

theorem trace (h : Expansion.Trace path text deps p ts codes) (defs : Providers deps)
    (books : Projection.Books codes := by exact Projection.init) : OutputRows (leaves ts) := by
  obtain ⟨emitted,fs⟩ := pass h.declarations defs books
  exact series h.fragments fs (Invocation.groupRows emitted)

open Vive.Surface.Frame.FamilyFragment.Body (align render Placement)

private theorem aligned {r : ExpandedRow} (h : Single r.text) (w : Nat) : Single (align r w).text := by
  unfold align
  dsimp only
  split
  · exact h
  · unfold Single
    dsimp only
    rw [Text.trimLeft]
    change '\n' ∉ List.replicate w ' ' ++ r.text.toList.dropWhile Char.isWhitespace
    simp only [List.mem_append,not_or]
    refine ⟨by simp,fun m => h ?_⟩
    rw [←List.takeWhile_append_dropWhile (l:=r.text.toList) (p:=Char.isWhitespace)]
    exact List.mem_append_right _ m

theorem file (h : Expansion.File key text deps rows codes) (defs : Providers deps)
    (books : Projection.Books codes := by exact Projection.init) : OutputRows rows := by
  obtain ⟨_,_,ts,plan,_,order,_,rfl⟩ := h
  have original := trace plan defs books
  cases order with
  | none => simpa [render] using original
  | some items =>
    intro r hit
    rw [render,Array.toList_map] at hit
    obtain ⟨at_,_,rfl⟩ := List.mem_map.mp hit
    have ok : Single (leaves ts).toArray[at_.index].text := original _ (by simp)
    unfold Placement.read
    dsimp only
    split
    · exact ok
    · exact aligned ok _

theorem reached_iff (defs : Providers deps) (src : expandFrame key text deps codes = .ok (some e))
    (books : Projection.Books codes := by exact Projection.init) :
    Mapped e i r ↔ ∃ address, Reached key text deps i address r codes := by
  obtain ⟨rows,plan,rfl⟩ := Expansion.source_iff.mp src
  change Mapped (packed rows) i r ↔ _
  rw [mapped_iff (file plan defs books),Expansion.reached_iff plan]

theorem physical_iff (defs : Providers deps) (src : expandFrame key text deps codes = .ok (some e))
    (books : Projection.Books codes := by exact Projection.init) :
    Visited e i r ↔ (∃ address, Reached key text deps i address r codes) ∧ Active e i r := by
  obtain ⟨rows,plan,rfl⟩ := Expansion.source_iff.mp src
  change Visited (packed rows) i r ↔ (∃ address, Reached key text deps i address r codes) ∧ Active (packed rows) i r
  rw [visited_iff (file plan defs books),Expansion.reached_iff plan]

theorem address {i : Nat} (defs : Providers deps) (src : expandFrame key text deps codes = .ok (some e))
    (row : (all e.source)[i]? = some raw)
    (books : Projection.Books codes := by exact Projection.init) :
    ∃ addr r, Reached key text deps i addr r codes ∧ r.text = raw.slice.toString ∧ e.site? raw.number = some r.origin := by
  obtain ⟨rows,plan,rfl⟩ := Expansion.source_iff.mp src
  obtain ⟨r,hit,text,site⟩ := actual (file plan defs books) row
  obtain ⟨addr,sub⟩ := (Expansion.reached_iff plan).mp hit
  exact ⟨addr,r,sub,text,site⟩

theorem standalone (src : expandFrame key text {} = .ok (some e)) :
    Mapped e i r ↔ ∃ address, Reached key text {} i address r := reached_iff empty src

end Lines

end ViveProofs.Parser.Family
