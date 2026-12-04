-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Published
import ViveProofs.CoreSyntax.Layouts.Regions

/-! An argument group expands to physical fields in declaration
    order. Public and private field names are ordinary operands,
    so the selectors and arm boundaries stay in source order. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line Slot)
open Vive.Frontend (parallelInputs)
open Layouts (Segments)
open Layouts.Cuts (Item)
open Schemas (Collection)
open Schemas.Groups (Generated Fields Expansion mirrored)
open Protocol.Groups (Substitution substitution)
open CoreSyntax.Physical.Bytes (Needed Ending)

theorem table (e : Expansion fs path p q ns) (schemas : Collection ms fs) (source : Fields p.frame) :
    Substitution ns := by
  rcases e with ⟨_,_,rfl⟩ | ⟨_,_,shape,names,entry,_⟩
  · exact fun _ => .inl rfl
  exact substitution schemas (mirrored schemas source shape entry) names

private theorem literal (ok : Generated s) : '.' ∉ s.toList ∧ '|' ∉ s.toList ∧ '>' ∉ s.toList := by
  have base {k} (h : Header.Name k) : '.' ∉ k.toList ∧ '|' ∉ k.toList ∧ '>' ∉ k.toList := by
    refine ⟨h.excludes ?_,h.excludes ?_,h.excludes ?_⟩ <;> unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial <;> decide
  rcases ok with h|⟨k,h,rfl⟩
  · exact base h
  obtain ⟨a,b,c⟩ := base h
  have str : Vive.Frontend.Layouts.hiddenName k = "(private field " ++ k ++ ")" := rfl
  rw [str]
  simp [String.toList] at *
  exact ⟨a,b,c⟩

theorem punctuation (ok : Generated s) : s ≠ "|" ∧ s ≠ "->" ∧ ¬Ending s := by
  obtain ⟨a,b,c⟩ := literal ok
  refine ⟨fun h => b (by rw [h]; decide),fun h => c (by rw [h]; decide),?_⟩
  rintro ⟨_,_,rfl⟩
  exact a (by simp [String.toList])

private theorem terms (c : Collection ms fs) (keys : Substitution ns) (selected : Schemas.Chosen fs w u)
    (mem : x ∈ (Schemas.names u.frame).map (Schemas.Groups.binding ns)) : Generated x := by
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨field,hit,rfl⟩ := List.mem_map.mp m
  have name_ := (selected.original c).1.ready.toProper.fields _ hit
  rcases keys field.name with eq | ⟨_,eq⟩
  · rw [eq]; exact .inl name_
  · exact .inr ⟨_,name_,eq⟩

structure Preserved (xs ys : List String) : Prop where
  selectors : Call.grants ys = Call.grants xs
  member : ∀ y ∈ ys, y ∈ xs ∨ Generated y

theorem Preserved.refl (xs) : Preserved xs xs := ⟨rfl,fun _ m => .inl m⟩

theorem Preserved.append (h : Preserved xs ys) (g : Preserved us vs) : Preserved (xs++us) (ys++vs) := by
  constructor
  · have add (a b) : Call.grants (a++b) = Call.grants a ++ Call.grants b := List.filter_append ..
    rw [add,add,h.selectors,g.selectors]
  · intro x m
    rcases List.mem_append.mp m with m|m
    · exact (h.member x m).imp_left (List.mem_append_left us)
    · exact (g.member x m).imp_left (List.mem_append_right xs)

private theorem kept (c : Collection ms fs) (keys : Substitution ns) (t : Item fs ns x ys) : Preserved [x] ys := by
  rcases t with ⟨u,sel,rfl⟩ | ⟨_,rfl⟩
  · have mark := sel.marker
    have no : ¬Call.grant x := by
      change x.toList.head? = some '%' at mark
      unfold Call.grant; rw [mark]; decide
    refine ⟨?_,fun _ m => .inr (terms c keys sel m)⟩
    simp only [Call.grants,List.filter_cons,no,Bool.false_eq_true,if_false,List.filter_nil,List.filter_eq_nil_iff]
    exact fun _ m => generated (terms c keys sel m)
  · exact .refl _

theorem groups (c : Collection ms fs) (keys : Substitution ns) (arg : Layouts.Segments (Item fs ns) xs ys) : Preserved xs ys := by
  obtain ⟨blocks,s,rfl⟩ := arg
  induction s with
  | nil => exact .refl _
  | cons part _ ih => exact (kept c keys part).append ih

theorem Preserved.excludes (h : Preserved xs ys) (ok : ∀ x, Generated x → x ≠ s) (no : s ∉ xs) : s ∉ ys :=
  fun m => (h.member s m).elim no (fun hit => ok s hit rfl)

theorem Preserved.needs (h : Preserved xs ys) (need : Needed ys) : Needed xs := by
  obtain ⟨s,hit,extent⟩ := need
  rcases h.member s hit with hit|hit
  · exact ⟨s,hit,extent⟩
  · exact ((punctuation hit).2.2 extent).elim

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
