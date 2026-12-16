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
  word ≠ "true" ∧ word ≠ "false" ∧ Grammar.Lexical.Name (Vive.Source.memberName word) true

@[simp] theorem inputName_iff : Frame.Family.inputName word ↔ InputName word := by
  simp [Frame.Family.inputName,booleanWord,InputName,Grammar.Lexical.name_iff,and_assoc]

@[simp] theorem inputLabel_iff : Reads Frame.Family.inputLabel s n t ↔
    token s = n ∧ InputName n.text ∧ advance s = t := by
  unfold Frame.Family.inputLabel readName
  simp only [reads_bind,reads_take,reads_get,and_assoc,exists_and_left,exists_eq_left']
  by_cases eq : token s = n <;> split <;> simp_all

def binderKey (s : Cursor) :=
  if (token s).text = "{" then Frame.Family.parameterKey {(token s) with text := "{" ++ (token (advance s)).text ++ "}"}
  else Frame.Family.parameterKey (token s)

def binderEnd (s : Cursor) :=
  if (token s).text = "{" then advance (advance (advance s)) else advance s

/-- An expanded static row can bind a rejoined name or a fragment-private symbol. -/
def Binder (joined : Bool) (s : Cursor) (key : String) (t : Cursor) :=
  (if (token s).text = "{" then
    InputName (token (advance s)).text ∧ (token (advance (advance s))).text = "}"
  else InputName (token s).text ∨ joined ∧ Frame.Family.joinedName (token s).text) ∧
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

def MoreNames (tuple selecting : Bool) (s : Cursor) (b : Bool) (t : Cursor) :=
  if tuple then Probe true "," s b t
  else if selecting then b = ((token s).text != "in" && (token s).text != "<eof>") ∧ s = t
  else Probe false "," s b t

theorem moreNames_iff : Reads (Frame.Family.moreNames tuple selecting) s b t ↔ MoreNames tuple selecting s b t := by
  cases tuple <;> cases selecting <;> cases b <;> simp [Frame.Family.moreNames,MoreNames,Probe,and_assoc,exists_and_left,exists_eq_left',and_comm]
  constructor
  · rintro ⟨a,h1,h2,h3,rfl⟩; exact ⟨h3,h1,h2⟩
  · rintro ⟨h3,h1,h2⟩; exact ⟨token s,h1,h2,h3,rfl⟩

theorem MoreNames.span (h : MoreNames tuple selecting s b t) : Span s t := by
  unfold MoreNames at h
  split at h
  · exact h.span
  split at h
  · rw [←h.2]; exact .refl
  · exact h.span

theorem MoreNames.same (h : MoreNames false selecting s b t) : s = t := by
  cases selecting <;> exact h.2

theorem MoreNames.live (h : MoreNames tuple selecting s true t) : (token s).text ≠ "<eof>" := by
  cases tuple <;> cases selecting <;> simp [MoreNames,Probe] at h
  all_goals simp_all
  cases h.2; exact h.1.2

def Parameters (tuple : Bool) (s : Cursor) (names : List String) (t : Cursor) (joined selection := false)
    (index? : Option String := none) :=
  let columns := Frame.Family.boundNames selection (index?.toList ++ names)
  let key := if selection && joined && !columns.tail.isEmpty then
      let roots := Frame.Family.columnRoots t (names.length + index?.isSome.toNat) Frame.Family.roleKey
      Frame.Family.columnRole roots Frame.Family.roleKey
    else Frame.Family.roleKey
  (columns.map key).Nodup ∧ ∃ u,
    Series (Binder joined) (MoreNames tuple selection) s names u ∧ Required tuple ")" u t

theorem Parameters.distinct (h : Parameters tuple s xs t joined selection index?) :
    (Frame.Family.boundNames selection (index?.toList ++ xs)).Nodup := by
  have unique := h.1
  unfold List.Nodup at unique ⊢
  rw [List.pairwise_map] at unique
  exact unique.imp (by intro a b ne eq; exact ne (congrArg _ eq))

private theorem finish_iff (names : Array String) (keys : Cursor → List String) :
    Reads (do
      let c ← get
      unless Vive.allDistinct (keys c) do syntaxError (← peek) "duplicate family parameter"
      return names) s xs t ↔ (keys s).Nodup ∧ names = xs ∧ s = t := by
  rw [reads_bind]
  simp only [reads_get,and_assoc,exists_and_left,exists_eq_left']
  by_cases ok : Vive.allDistinct (keys s) <;> simp [←CoreSyntax.allDistinct_iff,ok]

theorem parameters_iff : Reads (Frame.Family.parameters tuple joined selection (index? := index?)) s names t ↔
    Parameters tuple s names.toList t joined selection index? := by
  unfold Frame.Family.parameters Parameters
  rw [reads_bind]
  simp only [series_as binder_iff moreNames_iff,require_then,finish_iff]
  constructor
  · rintro ⟨xs,u,items,_,close,nd,rfl,rfl⟩
    exact ⟨nd,u,items,close⟩
  · rintro ⟨nd,u,items,close⟩
    exact ⟨names,u,items,t,close,nd,rfl,rfl⟩

theorem Parameters.nonempty (h : Parameters tuple s xs t joined selection index?) : xs ≠ [] := by
  obtain ⟨_,u,items,_⟩ := h
  exact items.nonempty

theorem Parameters.span (h : Parameters tuple s xs t joined selection index?) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨_,u,items,close⟩ := h
  obtain ⟨i,lt⟩ := items.span Binder.span MoreNames.span
  exact ⟨i.trans close.span, Nat.lt_of_lt_of_le lt close.span.2⟩

theorem Parameters.single (h : Parameters false s xs t joined false) : xs = [binderKey s] ∧ t = binderEnd s := by
  obtain ⟨_,u,items,close⟩ := h
  cases items with
  | last one stop =>
    exact ⟨by rw [one.2.1],(one.2.2.trans (stop.2.trans close)).symm⟩
  | next _ more _ => simp [MoreNames,Probe] at more

end ViveProofs.Parser.Family
