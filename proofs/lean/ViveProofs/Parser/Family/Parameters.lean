-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Series
import ViveProofs.CoreSyntax.Header.Distinct

/-! A parenthesized family parameter list collects identifiers in order,
    while a plain binder consumes one identifier. Names are distinct. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def Required (enabled : Bool) (symbol : String) (s t : Cursor) :=
  if enabled then (token s).text = symbol ∧ advance s = t else s = t

theorem require_then {enabled : Bool} {p : Parse α} :
    Reads (do
      if enabled then expect symbol
      p) s x t ↔ ∃ u, Required enabled symbol s u ∧ Reads p u x t := by
  cases enabled <;> simp [Required,and_assoc,exists_and_left]

theorem Required.span (h : Required enabled symbol s t) : Span s t := by
  cases enabled
  · subst t; exact .refl
  · rw [← h.2]; exact .advance

def Probe (enabled : Bool) (symbol : String) (s : Cursor) (b : Bool) (t : Cursor) :=
  if enabled && (token s).text == symbol then b = true ∧ advance s = t else b = false ∧ s = t

theorem probe_iff {enabled : Bool} :
    Reads (if enabled then accept symbol else pure false) s b t ↔ Probe enabled symbol s b t := by
  cases enabled <;> cases b <;> simp [Probe]

theorem Probe.span (h : Probe enabled symbol s b t) : Span s t := by
  unfold Probe at h
  split at h <;> rw [←h.2]
  · exact .advance
  · exact .refl

def Name (s : Cursor) (word : String) (t : Cursor) :=
  Named s (token s).text ∧ (token s).text = word ∧ advance s = t

theorem name_iff : Reads (do return (← identifier).text) s word t ↔ Name s word t := by
  simp [Name,and_assoc,exists_and_left]
  exact fun _ => and_comm

theorem Name.span (one : Name s word t) : Span s t ∧ s.pos < t.pos := by
  rw [←one.2.2]
  exact ⟨.advance,Nat.lt_succ_self _⟩

def Parameters (tuple : Bool) (s : Cursor) (names : List String) (t : Cursor) :=
  names.Nodup ∧ ∃ u, Series Name (Probe tuple ",") s names u ∧ Required tuple ")" u t

private theorem finish_iff (names : Array String) :
    Reads (do
      unless Vive.allDistinct names.toList do syntaxError (← peek) "duplicate family parameter"
      return names) s xs t ↔ names.toList.Nodup ∧ names = xs ∧ s = t := by
  by_cases ok : Vive.allDistinct names.toList <;> simp [←CoreSyntax.allDistinct_iff,ok]

theorem parameters_iff : Reads (Frame.Family.parameters tuple) s names t ↔ Parameters tuple s names.toList t := by
  unfold Frame.Family.parameters Parameters
  rw [reads_bind]
  simp only [series_as name_iff probe_iff,require_then,finish_iff]
  constructor
  · rintro ⟨xs,u,items,_,close,nd,rfl,rfl⟩
    exact ⟨nd,u,items,close⟩
  · rintro ⟨nd,u,items,close⟩
    exact ⟨names,u,items,t,close,nd,rfl,rfl⟩

theorem Parameters.nonempty (h : Parameters tuple s xs t) : xs ≠ [] := by
  obtain ⟨_,u,items,_⟩ := h
  exact items.nonempty

theorem Parameters.span (h : Parameters tuple s xs t) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨_,u,items,close⟩ := h
  obtain ⟨i,lt⟩ := items.span Name.span Probe.span
  exact ⟨i.trans close.span, Nat.lt_of_lt_of_le lt close.span.2⟩

theorem Parameters.single (h : Parameters false s xs t) : xs = [(token s).text] ∧ t = advance s := by
  obtain ⟨_,u,items,close⟩ := h
  cases items with
  | last one stop =>
    exact ⟨by rw [one.2.1],(one.2.2.trans (stop.2.trans close)).symm⟩
  | next _ more _ => simp [Probe] at more

end ViveProofs.Parser.Family
