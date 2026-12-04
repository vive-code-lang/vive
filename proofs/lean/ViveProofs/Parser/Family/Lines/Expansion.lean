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
  exact series h.fragments fs emitted

theorem file (h : Expansion.File key text deps rows codes) (defs : Providers deps)
    (books : Projection.Books codes := by exact Projection.init) : OutputRows rows := by
  obtain ⟨_,_,_,plan,_,rfl⟩ := h
  exact trace plan defs books

theorem reached_iff (defs : Providers deps) (src : expandFrame key text deps codes = .ok (some e))
    (books : Projection.Books codes := by exact Projection.init) :
    Mapped e i r ↔ ∃ address, Reached key text deps i address r codes := by
  obtain ⟨rows,plan,rfl⟩ := Expansion.source_iff.mp src
  rw [mapped_iff (file plan defs books),Expansion.reached_iff plan]

theorem physical_iff (defs : Providers deps) (src : expandFrame key text deps codes = .ok (some e))
    (books : Projection.Books codes := by exact Projection.init) :
    Visited e i r ↔ (∃ address, Reached key text deps i address r codes) ∧ Active e i r := by
  obtain ⟨rows,plan,rfl⟩ := Expansion.source_iff.mp src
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
