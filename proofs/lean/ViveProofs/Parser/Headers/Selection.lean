-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Number
import ViveProofs.Parser.Headers.Fields

/-! A selected place keeps its root, the initial named path and each
    indexed step, including the fields following that index. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor Token Expr)
open Vive.Surface.Frame (PlaceBinding PlaceNames parseName symbolText privateName)
open Vive.Surface.Frame.Logical (selection directFields placeIndex placeSubscript indexedFields placeNames)
open Declarations (Series manyWhile_iff)

def PlaceName (v : Token) :=
  v.text ≠ "true" ∧ v.text ≠ "false" ∧ (Grammar.Lexical.Name v.unquoted.text true ∨ Vive.Surface.Frame.privateName v.text)

def PlaceToken (s : Cursor) (v : Token) (t : Cursor) :=
  PlaceName (token s) ∧ (token s).unquoted = v ∧ advance s = t

theorem placeToken_iff : Reads Vive.Surface.Frame.parseName s v t ↔ PlaceToken s v t := by
  simp [parseName,Vive.Surface.Frame.bindingName,PlaceToken,PlaceName,Vive.Surface.booleanWord,Grammar.Lexical.name_iff,
    reads_ite,and_assoc,exists_and_left]

theorem PlaceToken.span (h : PlaceToken s v t) : Span s t := by rw [←h.2.2]; exact .advance

def DirectFields (s : Cursor) (fields : Array Token) (t : Cursor) :=
  Series (fun u => (token u).text = ".") (fun u => PlaceToken (advance u)) s fields.toList t

private theorem direct_iff : Reads directFields s fs t ↔ DirectFields s fs t := by
  have item {u k v} : Reads (Vive.Surface.take *> parseName) u k v ↔ PlaceToken (advance u) k v := by
    change Reads (Vive.Surface.take >>= fun _ => parseName) u k v ↔ _
    simp [placeToken_iff,and_assoc,exists_and_left]
  simp only [directFields,manyWhile_iff item,beq_iff_eq,DirectFields]

theorem DirectFields.span (h : DirectFields s fs t) : Span s t :=
  Series.span h (fun one => Span.advance.trans one.span)

def PlaceIndex (s : Cursor) (i : Expr) (t : Cursor) :=
  if (token s).text.front.isDigit then
    ∃ n, Grammar.Lexical.Integer (token s).text n ∧ advance s = t ∧ Expr.literal (token s) n = i
  else ∃ key, PlaceToken s key t ∧ Expr.name key = i

private theorem index_iff : Reads placeIndex s i t ↔ PlaceIndex s i t := by
  by_cases digit : (token s).text.front.isDigit <;>
    simp [placeIndex,PlaceIndex,placeToken_iff,integer_read,digit,and_assoc,exists_and_left]

theorem PlaceIndex.span (h : PlaceIndex s i t) : Span s t := by
  unfold PlaceIndex at h
  split at h
  · obtain ⟨_,_,rfl,_⟩ := h; exact .advance
  · obtain ⟨_,key,_⟩ := h; exact key.span

def PlaceSubscript (s : Cursor) (i : Expr) (t : Cursor) :=
  if (token s).text = "@" then
    ∃ j, PlaceIndex (advance s) j t ∧ Expr.unary (token s) j = i
  else PlaceIndex s i t

private theorem subscript_iff : Reads (placeSubscript placeIndex) s i t ↔ PlaceSubscript s i t := by
  by_cases byte : (token s).text = "@" <;>
    simp [placeSubscript,PlaceSubscript,index_iff,byte,and_assoc,exists_and_left]

theorem PlaceSubscript.span (h : PlaceSubscript s i t) : Span s t := by
  unfold PlaceSubscript at h
  split at h
  · obtain ⟨_,j,_⟩ := h; exact Span.advance.trans j.span
  · exact h.span

def IndexedFields (s : Cursor) (step : Expr × Array Token) (t : Cursor) :=
  ∃ u, PlaceSubscript (advance s) step.1 u ∧ (token u).text = "]" ∧ DirectFields (advance u) step.2 t

private theorem indexed_iff : Reads indexedFields s v t ↔ IndexedFields s v t := by
  cases v
  simp [indexedFields,IndexedFields,subscript_iff,direct_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,u,x,close,fields,rfl⟩; exact ⟨u,x,close,fields⟩
  · rintro ⟨u,x,close,fields⟩; exact ⟨_,u,x,close,fields,rfl⟩

theorem IndexedFields.span (h : IndexedFields s step t) : Span s t := by
  obtain ⟨_,idx,_,tail⟩ := h
  exact Span.advance.trans (idx.span.trans (Span.advance.trans tail.span))

def SelectedNames (all : Bool) (rename last : Option Token) (s : Cursor) (names : PlaceNames) (t : Cursor) :=
  if all then .fields [] = names ∧ s = t else
  match rename with
  | some n => .alias n = names ∧ s = t
  | none =>
    if (token s).text = "(" then
      ∃ fs u, OpeningFields (advance s) fs u ∧ (token u).text = ")" ∧ advance u = t ∧ .fields fs = names
    else ∃ n, last = some n ∧ .alias n = names ∧ s = t

private theorem selected_iff : Reads (placeNames root all rename last) s names t ↔ SelectedNames all rename last s names t := by
  cases all
  · cases rename
    · cases last <;> by_cases mark : (token s).text = "(" <;>
        simp [placeNames,SelectedNames,accept_bind,openingFields_iff,mark,and_assoc,exists_and_left]
    · simp [placeNames,SelectedNames]
  · simp [placeNames,SelectedNames]

theorem SelectedNames.span (h : SelectedNames all rename last s v t) : Span s t := by
  cases all
  · cases rename
    · simp only [SelectedNames,Bool.false_eq_true,↓reduceIte] at h
      split at h
      · obtain ⟨_,_,fields,_,rfl,_⟩ := h
        exact Span.advance.trans (fields.span.trans Span.advance)
      · obtain ⟨_,_,_,rfl⟩ := h; exact .refl
    · rw [←h.2]; exact .refl
  · rw [←h.2]; exact .refl

def Selection (target : Token) (all : Bool) (rename : Option Token) (s : Cursor) (binding : PlaceBinding) (t : Cursor) :=
  ∃ fields u, ∃ items : Array (Expr × Array Token), ∃ v names,
    DirectFields s fields u ∧
    Series (fun w => (token w).text = "[") IndexedFields u items.toList v ∧
    SelectedNames all rename ((items.back?.map Prod.snd).getD fields).back? v names t ∧
    ⟨target,".".intercalate (target.text :: fields.toList.map Token.text),names,
      items.toList.map fun (i,fs) => (i,fs.toList.map Token.text)⟩ = binding

theorem selection_iff : Reads (selection target all rename) s binding t ↔ Selection target all rename s binding t := by
  simp [selection,Selection,manyWhile_iff indexed_iff,direct_iff,selected_iff,and_assoc,exists_and_left]

theorem Selection.span (h : Selection target all rename s binding t) : Span s t := by
  obtain ⟨_,_,_,_,_,fields,items,names,_⟩ := h
  exact fields.span.trans ((items.span IndexedFields.span).trans names.span)

theorem Selection.target (h : Selection root all rename s binding t) : binding.target = root := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h
  rfl

end ViveProofs.Parser.Headers
