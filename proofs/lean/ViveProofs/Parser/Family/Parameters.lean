-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Series
import ViveProofs.Grammar.Lexical
import ViveProofs.CoreSyntax.Header.Distinct

/-! A parenthesized family parameter list collects identifiers in order,
    while a plain static header binds names through the next in. Bound names are distinct. -/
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
  Vive.Surface.validName (token s).text ∧ (token s).text = word ∧ advance s = t

theorem name_iff : Reads (do return (← declaredName).text) s word t ↔ Name s word t := by
  simp [Name,and_assoc,exists_and_left]
  exact fun _ => and_comm

theorem Name.span (one : Name s word t) : Span s t ∧ s.pos < t.pos := by
  rw [←one.2.2]
  exact ⟨.advance,Nat.lt_succ_self _⟩

def InputName (word : String) :=
  ¬Frame.Family.keyword word ∧ Grammar.Lexical.Name (Vive.Source.memberName word) true

@[simp] theorem inputName_iff : Frame.Family.inputName word ↔ InputName word := by
  simp [Frame.Family.inputName,InputName,Grammar.Lexical.name_iff]

/-- Escaping a grammar word selects an identifier. Its bare spelling cannot bind. -/
theorem keyword_name (name raw : String) (key : Frame.Family.keyword name)
    (head : raw.front = '`') (ordinary : ¬Frame.privateName raw)
    (word : Vive.Source.memberName raw = name) :
    ¬ InputName name ∧ Frame.Family.operandKey raw = "`" ++ name ++ "`" := by
  simp [InputName, Frame.Family.operandKey, Frame.Family.bindingName, head, ordinary, word, key]

/-- Each written binder consumes one identifier. An expanded loop
    can also bind a private local from the issuing fragment. -/
def Binder (joined : Bool) (s : Cursor) (key : String) (t : Cursor) :=
  (InputName (token s).text ∨ joined ∧ Frame.privateName (token s).text) ∧
  Frame.Family.parameterKey (token s) = key ∧ advance s = t

theorem binder_iff : Reads (Frame.Family.parameter joined) s key t ↔ Binder joined s key t := by
  by_cases ok : Frame.Family.inputName (token s).text || joined && Frame.privateName (token s).text
  all_goals
    simp [Frame.Family.parameter,readName,Binder,ok,and_assoc,exists_and_left]
    simp_all [and_comm]

theorem Binder.span (one : Binder joined s key t) : Span s t ∧ s.pos < t.pos := by
  rw [←one.2.2]
  exact ⟨.advance,Nat.lt_succ_self _⟩

def MoreNames (tuple : Bool) (s : Cursor) (b : Bool) (t : Cursor) :=
  if tuple then Probe true "," s b t
  else b = ((token s).text != "in" && (token s).text != "<eof>") ∧ s = t

theorem moreNames_iff : Reads (Frame.Family.moreNames tuple) s b t ↔ MoreNames tuple s b t := by
  cases tuple <;> cases b <;> simp [Frame.Family.moreNames,MoreNames,Probe,and_assoc,exists_and_left,exists_eq_left',and_comm]
  constructor
  · rintro ⟨a,h1,h2,h3,rfl⟩; exact ⟨h3,h1,h2⟩
  · rintro ⟨h3,h1,h2⟩; exact ⟨token s,h1,h2,h3,rfl⟩

theorem MoreNames.span (h : MoreNames tuple s b t) : Span s t := by
  cases tuple
  · rw [←h.2]; exact .refl
  · exact Probe.span h

theorem MoreNames.same (h : MoreNames false s b t) : s = t := h.2

theorem MoreNames.live (h : MoreNames tuple s true t) : (token s).text ≠ "<eof>" := by
  cases tuple <;> simp [MoreNames,Probe] at h
  all_goals simp_all
  cases h.2; exact h.1.2

def Parameters (tuple : Bool) (s : Cursor) (names : List String) (t : Cursor) (joined : Bool)
    (index? : Option String) :=
  (Frame.Family.boundNames (index?.toList ++ names)).Nodup ∧ ∃ u,
    Series (Binder joined) (MoreNames tuple) s names u ∧ Required tuple ")" u t

private theorem finish_iff (names : Array String) (keys : List String) :
    Reads (do
      unless Vive.allDistinct keys do syntaxError (← peek) "duplicate family parameter"
      return names) s xs t ↔ keys.Nodup ∧ names = xs ∧ s = t := by
  by_cases ok : Vive.allDistinct keys <;> simp [←CoreSyntax.allDistinct_iff,ok]

theorem parameters_iff : Reads (Frame.Family.parameters tuple joined index?) s names t ↔
    Parameters tuple s names.toList t joined index? := by
  unfold Frame.Family.parameters Parameters
  rw [reads_bind]
  simp only [series_as binder_iff moreNames_iff,require_then,finish_iff]
  constructor
  · rintro ⟨xs,u,items,_,close,nd,rfl,rfl⟩
    exact ⟨nd,u,items,close⟩
  · rintro ⟨nd,u,items,close⟩
    exact ⟨names,u,items,t,close,nd,rfl,rfl⟩

theorem Parameters.nonempty (h : Parameters tuple s xs t joined index?) : xs ≠ [] := by
  obtain ⟨_,u,items,_⟩ := h
  exact items.nonempty

theorem Parameters.span (h : Parameters tuple s xs t joined index?) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨_,u,items,close⟩ := h
  obtain ⟨i,lt⟩ := items.span Binder.span MoreNames.span
  exact ⟨i.trans close.span, Nat.lt_of_lt_of_le lt close.span.2⟩

end ViveProofs.Parser.Family
