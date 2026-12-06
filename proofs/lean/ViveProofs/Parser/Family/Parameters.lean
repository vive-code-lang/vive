-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Series
import ViveProofs.CoreSyntax.Header.Distinct

/-! A parenthesized family parameter list collects identifiers in order,
    while a plain binder consumes one identifier. Bound names are distinct. -/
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

def binderKey (s : Cursor) :=
  if (token s).text = "{" then "{" ++ (token (advance s)).text ++ "}" else (token s).text

def binderEnd (s : Cursor) :=
  if (token s).text = "{" then advance (advance (advance s)) else advance s

/-- Only nested static rows may have rejoined a braced binder. -/
def Binder (joined : Bool) (s : Cursor) (key : String) (t : Cursor) :=
  (if (token s).text = "{" then
    Named (advance s) (token (advance s)).text ∧ (token (advance (advance s))).text = "}"
  else Named s (token s).text ∨ joined ∧ Frame.Family.joinedName (token s).text) ∧
  binderKey s = key ∧ binderEnd s = t

theorem binder_iff : Reads (Frame.Family.parameter joined) s key t ↔ Binder joined s key t := by
  by_cases open_ : (token s).text = "{"
  · simpa [Frame.Family.parameter,Binder,binderKey,binderEnd,open_,and_assoc,exists_and_left] using
      (fun _ _ => and_comm)
  · by_cases join : joined = true ∧ Frame.Family.joinedName (token s).text = true
    · simp [Frame.Family.parameter,Binder,binderKey,binderEnd,open_,join,and_assoc,exists_and_left]
      exact and_comm
    · simp [Frame.Family.parameter,Binder,binderKey,binderEnd,open_,join,and_assoc,exists_and_left]
      exact fun _ => and_comm

theorem Binder.span (one : Binder joined s key t) : Span s t ∧ s.pos < t.pos := by
  rw [←one.2.2]
  unfold binderEnd
  split
  · exact ⟨(Span.advance.trans .advance).trans .advance,by simp [advance]; omega⟩
  · exact ⟨.advance,Nat.lt_succ_self _⟩

def Parameters (tuple : Bool) (s : Cursor) (names : List String) (t : Cursor) (joined selection := false) :=
  ((Frame.Family.boundNames selection names).map Frame.Family.unbraced).Nodup ∧ ∃ u,
    Series (Binder joined) (Probe tuple ",") s names u ∧ Required tuple ")" u t

theorem Parameters.distinct (h : Parameters tuple s xs t joined selection) : (Frame.Family.boundNames selection xs).Nodup := by
  have unique := h.1
  unfold List.Nodup at unique ⊢
  rw [List.pairwise_map] at unique
  exact unique.imp (by intro a b ne eq; exact ne (congrArg _ eq))

private theorem finish_iff (names : Array String) :
    Reads (do
      unless Vive.allDistinct ((Frame.Family.boundNames selection names.toList).map Frame.Family.unbraced) do syntaxError (← peek) "duplicate family parameter"
      return names) s xs t ↔ ((Frame.Family.boundNames selection names.toList).map Frame.Family.unbraced).Nodup ∧ names = xs ∧ s = t := by
  by_cases ok : Vive.allDistinct ((Frame.Family.boundNames selection names.toList).map Frame.Family.unbraced) <;> simp [←CoreSyntax.allDistinct_iff,ok]

theorem parameters_iff : Reads (Frame.Family.parameters tuple joined selection) s names t ↔ Parameters tuple s names.toList t joined selection := by
  unfold Frame.Family.parameters Parameters
  rw [reads_bind]
  simp only [series_as binder_iff probe_iff,require_then,finish_iff]
  constructor
  · rintro ⟨xs,u,items,_,close,nd,rfl,rfl⟩
    exact ⟨nd,u,items,close⟩
  · rintro ⟨nd,u,items,close⟩
    exact ⟨names,u,items,t,close,nd,rfl,rfl⟩

theorem Parameters.nonempty (h : Parameters tuple s xs t joined selection) : xs ≠ [] := by
  obtain ⟨_,u,items,_⟩ := h
  exact items.nonempty

theorem Parameters.span (h : Parameters tuple s xs t joined selection) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨_,u,items,close⟩ := h
  obtain ⟨i,lt⟩ := items.span Binder.span Probe.span
  exact ⟨i.trans close.span, Nat.lt_of_lt_of_le lt close.span.2⟩

theorem Parameters.single (h : Parameters false s xs t joined selection) : xs = [binderKey s] ∧ t = binderEnd s := by
  obtain ⟨_,u,items,close⟩ := h
  cases items with
  | last one stop =>
    exact ⟨by rw [one.2.1],(one.2.2.trans (stop.2.trans close)).symm⟩
  | next _ more _ => simp [Probe] at more

end ViveProofs.Parser.Family
