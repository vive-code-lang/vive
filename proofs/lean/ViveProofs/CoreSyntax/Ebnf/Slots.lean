-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.TypeForms
import ViveProofs.CoreSyntax.Resolved.Slots
import ViveProofs.Text.Pattern
import ViveProofs.Text.Suffix

/-! The resolved name, vacancy marker, type and loan roots of a
    physical storage slot supply the terminals of typed-slot. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal token ref)
open Resolved (Annotation)
open Text (compact)
open Vive.Core (TypeScope)
local infixl:60 " ⋅ " => Rule.seq

private abbrev name := token "NAME"
private abbrev maybe := Rule.optional (literal "?")
private abbrev origins := Rule.optional (ref "slot-origins")
private abbrev root := token "LOAN-ROOT"
private abbrev names := root ⋅ Rule.many (literal "|" ⋅ root)
private abbrev originList := literal "@" ⋅ names
private abbrev pair := literal "@" ⋅ root ⋅ literal "&" ⋅ root
private abbrev form := (name ⋅ maybe) ⋅ literal ":" ⋅ (storageType ⋅ origins)

def slots : Rules := [("slot-origins",originList),("slot-origins",pair),("typed-slot",form)]

private theorem compact_join (sep : String) (h : compact sep = sep) (items : List String) :
    compact (sep.intercalate items) = sep.intercalate (items.map compact) := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs; rfl
    rw [Text.intercalate_cons _ _ _ empty,Text.compact_append,Text.compact_append,h,ih,
      List.map_cons,Text.intercalate_cons _ _ _ (by simpa using empty)]

private theorem compact_quote (h : Grammar.Lexical.QuotedOperand s) : compact s = s := by
  rcases h with rfl | rfl | rfl <;> rfl

private theorem compact_lender (h : Resolved.Lender s) : Resolved.Lender (compact s) := by
  rcases h with id_ | (quote | marked | hidden) | ⟨dot,parts⟩
  · rw [Types.packed_name id_]; exact .inl id_
  · rw [compact_quote quote]; exact .inr (.inl (.inl quote))
  · open Vive.Identifier in
    simp only [privateName,Bool.and_eq_true,Text.extractPrefix_iff] at marked
    obtain ⟨tail,e⟩ := (Text.startsWith_iff s privatePrefix).mp marked.2
    have spelling : s = privatePrefix ++ String.mk tail := congrArg String.mk e
    rw [spelling,Text.compact_append,show compact privatePrefix = privatePrefix from rfl]
    right; left; right; left
    simp only [privateName,Bool.and_eq_true,Text.extractPrefix_iff]
    constructor
    · exact (Text.front_iff _ '#' (by decide)).mpr rfl
    · exact (Text.startsWith_iff ..).mpr ⟨_,rfl⟩
  · right; left; right; right
    simp only [Vive.Frontend.Layouts.hiddenOperand,Bool.and_eq_true,Text.startsWith_iff,Text.endsWith_iff] at hidden ⊢
    obtain ⟨⟨tail,first⟩,⟨head,last⟩⟩ := hidden
    constructor
    · exact ⟨Text.squeeze tail,by change Text.squeeze s.toList = _; rw [first,Text.squeeze_append]; rfl⟩
    · exact ⟨Text.squeeze head,by change Text.squeeze s.toList = _; rw [last,Text.squeeze_append]; rfl⟩
  · have ids : (s.splitOn ".").map compact = s.splitOn "." := by
      cases eq : s.splitOn "." with
      | nil => rfl
      | cons x xs =>
        rw [eq] at parts
        have hx : compact x = x := parts.1.elim Types.packed_name compact_quote
        have tail : xs.map compact = xs := (List.map_congr_left (fun n m => Types.packed_name (parts.2 n m))).trans (List.map_id _)
        simp [hx,tail]
    have eq : compact s = s := calc
      _ = compact (String.intercalate "." (s.splitOn ".")) := congrArg compact (Text.Pattern.joined ..).symm
      _ = s := by rw [compact_join _ rfl,ids,Text.Pattern.joined]
    rw [eq]; exact .inr (.inr ⟨dot,parts⟩)

private theorem packedRoot (h : Resolved.Lender s) : Packed g root (compact s) := by
  refine ⟨_,token_iff.mpr ⟨_,rfl,?_⟩,(pack_one _).symm⟩
  change (Vive.Frontend.Header.lender (compact s)).isOk
  rw [Resolved.lender_iff.mpr ⟨compact_lender h,rfl⟩]; rfl

private theorem origin_suffix (link : Supplies g slots) (ann : Annotation raw ty o) :
    ∃ post, raw = ty ++ post ∧ Packed g origins (compact post) := by
  cases ann with
  | plain h =>
    have e : ty = raw := h.join
    exact ⟨"",by simp [e],Packed.absent⟩
  | @pair _ _ roots first second goodA goodB =>
    rename_i p q
    have e : ty ++ "@" ++ roots = raw := first.join
    have split_ : p ++ "&" ++ q = roots := second.join
    have term := (((Packed.lit (g := g) "@").seq (packedRoot goodA)).seq (Packed.lit "&")).seq (packedRoot goodB)
    have accepted := term.grant (link "slot-origins" pair (by simp [slots]))
    refine ⟨"@" ++ p ++ "&" ++ q,by rw [←e,←split_]; simp [String.append_assoc],?_⟩
    simp only [Text.compact_append]; exact accepted.present
  | @choices first rest roots names src pipe items valid =>
    have e : ty ++ "@" ++ roots = raw := src.join
    have noPair : names = roots := pipe.join
    have text : String.intercalate "|" (first::rest) = names := items.join
    have list : Packed g (root ⋅ Rule.many (literal "|" ⋅ root)) (compact (String.intercalate "|" (first::rest))) := by
      rw [compact_join _ rfl]
      apply Packed.list "|" (by simp)
      intro n mem
      obtain ⟨s,h,rfl⟩ := List.mem_map.mp mem
      exact packedRoot (valid s h)
    have accepted := ((Packed.lit "@").seq list).grant (link "slot-origins" originList (by simp [slots]))
    refine ⟨"@" ++ names,by rw [←e,←noPair,String.append_assoc],?_⟩
    rw [Text.compact_append,←text]; exact accepted.present

theorem type_with_origins (link : Supplies g slots) (ctors : Supplies g constructors) (nums : Numbers g)
    (ann : Annotation raw ty o) (body : Types.Form ty t) :
    Packed g (storageType ⋅ origins) (compact raw) := by
  obtain ⟨post,rfl,ending⟩ := origin_suffix link ann
  rw [Text.compact_append]
  exact (source_type ctors nums body).seq ending

private theorem slot_name (h : Header.SlotName raw n vacant) : Packed g (name ⋅ maybe) (compact raw) := by
  obtain ⟨valid,src⟩ := h
  have spelling : raw = n ++ String.mk (Header.vacancy vacant) := congrArg String.mk src
  rw [spelling,Text.compact_append,Types.packed_name valid]
  refine (Packed.name valid).seq ?_
  cases vacant
  · exact Packed.absent
  · exact (Packed.lit "?").present

theorem typed_slot (link : Supplies g slots) (ctors : Supplies g constructors) (nums : Numbers g) (scope : TypeScope)
    (read : Vive.Frontend.Header.slot scope.resolve params loc word = .ok result) :
    Packed g (ref "typed-slot") (compact word) := by
  obtain ⟨head,raw,_,_,_,_,_,split_,id_,ann,ty,_⟩ := (Resolved.slot_iff _).mp read
  have src : head ++ ":" ++ raw = word := split_.join
  rw [←src]
  rw [Text.compact_append,Text.compact_append,show compact ":" = ":" from rfl]
  obtain ⟨_,form_,_⟩ := ty
  have term := ((slot_name id_).seq (Packed.lit ":")).seq (type_with_origins link ctors nums ann form_)
  exact term.grant (link "typed-slot" form (by simp [slots]))

end ViveProofs.CoreSyntax.Ebnf
