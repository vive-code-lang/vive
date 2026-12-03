-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.TypeForms
import ViveProofs.CoreSyntax.Resolved.Slots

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
private abbrev names := name ⋅ Rule.many (literal "|" ⋅ name)
private abbrev alternatives := literal "@" ⋅ names
private abbrev pair := literal "@" ⋅ name ⋅ literal "&" ⋅ name
private abbrev form := (name ⋅ maybe) ⋅ literal ":" ⋅ (storageType ⋅ origins)

def slots : Rules := [("slot-origins",alternatives),("slot-origins",pair),("typed-slot",form)]

private theorem compact_names (items : List String) (ok : ∀ s ∈ items, Header.Name s) :
    compact (String.intercalate "|" items) = String.intercalate "|" items := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    have h := Types.packed_name (ok x (by simp))
    by_cases empty : xs = []
    · subst xs; exact h
    rw [Text.intercalate_cons _ _ _ empty,Text.compact_append,Text.compact_append,h,
      ih (fun x m => ok _ (List.mem_cons_of_mem _ m))]
    rfl

private theorem origin_suffix (link : Supplies g slots) (ann : Annotation raw ty o) :
    ∃ post, raw = ty ++ post ∧ compact post = post ∧ Packed g origins post := by
  cases ann with
  | plain h =>
    have e : ty = raw := h.join
    exact ⟨"",by simp [e],rfl,Packed.absent⟩
  | @pair _ _ roots first second goodA goodB =>
    rename_i p q
    have e : ty ++ "@" ++ roots = raw := first.join
    have split_ : p ++ "&" ++ q = roots := second.join
    have term := (((Packed.lit (g := g) "@").seq (Packed.name goodA)).seq (Packed.lit "&")).seq (Packed.name goodB)
    have accepted := term.grant (link "slot-origins" pair (by simp [slots]))
    refine ⟨_,by rw [← e,←split_]; simp [String.append_assoc],?_,accepted.present⟩
    simp only [Text.compact_append,Types.packed_name goodA,Types.packed_name goodB]
    rfl
  | @choices first rest roots names src pipe items valid =>
    have e : ty ++ "@" ++ roots = raw := src.join
    have noPair : names = roots := pipe.join
    have text : String.intercalate "|" (first::rest) = names := items.join
    have list : Packed g (name ⋅ Rule.many (literal "|" ⋅ name)) (String.intercalate "|" (first::rest)) :=
      Packed.list "|" (by simp) (fun _ m => Packed.name (valid _ m))
    have accepted := ((Packed.lit "@").seq list).grant (link "slot-origins" alternatives (by simp [slots]))
    refine ⟨_,by rw [←e,←noPair,←text,String.append_assoc],?_,accepted.present⟩
    rw [Text.compact_append,compact_names _ valid]; rfl

private theorem type_with_origins (link : Supplies g slots) (ctors : Supplies g constructors) (nums : Numbers g)
    (ann : Annotation raw ty o) (body : Types.Denotes scope params ty t) (noDot : '.' ∉ raw.toList) :
    Packed g (storageType ⋅ origins) (compact raw) := by
  obtain ⟨post,rfl,short,ending⟩ := origin_suffix link ann
  have plain : '.' ∉ ty.toList := fun m => noDot (List.mem_append_left _ m)
  obtain ⟨_,term,_⟩ := body
  rw [Text.compact_append,short]
  exact (source_type ctors nums term plain).seq ending

private theorem slot_name (h : Header.SlotName raw n vacant) : Packed g (name ⋅ maybe) (compact raw) := by
  obtain ⟨valid,src⟩ := h
  have spelling : raw = n ++ String.mk (Header.vacancy vacant) := congrArg String.mk src
  rw [spelling,Text.compact_append,Types.packed_name valid]
  refine (Packed.name valid).seq ?_
  cases vacant
  · exact Packed.absent
  · exact (Packed.lit "?").present

theorem typed_slot (link : Supplies g slots) (ctors : Supplies g constructors) (nums : Numbers g) (scope : TypeScope)
    (read : Vive.Frontend.Header.slot scope.resolve params loc word = .ok result) (plain : '.' ∉ word.toList) :
    Packed g (ref "typed-slot") (compact word) := by
  obtain ⟨head,raw,_,_,_,_,_,split_,id_,ann,ty,_⟩ := (Resolved.slot_iff _).mp read
  have src : head ++ ":" ++ raw = word := split_.join
  rw [←src] at plain ⊢
  have clear : '.' ∉ raw.toList := fun m => plain (List.mem_append_right _ m)
  rw [Text.compact_append,Text.compact_append,show compact ":" = ":" from rfl]
  have term := ((slot_name id_).seq (Packed.lit ":")).seq (type_with_origins link ctors nums ann ty clear)
  exact term.grant (link "typed-slot" form (by simp [slots]))

end ViveProofs.CoreSyntax.Ebnf
