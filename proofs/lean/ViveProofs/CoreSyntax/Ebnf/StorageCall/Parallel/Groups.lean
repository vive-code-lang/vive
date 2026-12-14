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
open Schemas.Groups (Generated)
open CoreSyntax.Physical.Bytes (Needed Ending)

theorem punctuation (ok : Generated s) : s ≠ "|" ∧ s ≠ "->" ∧ ¬Ending s := by
  have free : '.' ∉ s.toList := by
    rcases ok with h | ⟨fr,k,hf,h,rfl⟩
    · exact Schemas.clear_name h
    have clean := Schemas.clear_name h
    have text (x : String) : toString x = x := rfl
    simp [Vive.Frontend.Layouts.hiddenName,text,Schemas.Clear,String.toList] at *
    exact ⟨hf,clean⟩
  have no : ¬Ending s := by
    rintro ⟨_,_,rfl⟩
    exact free (by simp [String.toList])
  refine ⟨?_,?_,no⟩
  all_goals rcases ok with h | ⟨fr,k,_,_,rfl⟩
  all_goals first
    | intro eq; subst s; have := h.excludes (c := '|') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide); exact this (by decide)
    | intro eq; subst s; have := h.excludes (c := '>') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide); exact this (by decide)
    | intro eq; have bad := congrArg (fun s : String => s.toList.head?) eq; cases bad

private theorem terms (c : Collection ms fs) (selected : Schemas.Chosen fs w u)
    (mem : x ∈ (Schemas.names u.frame).map (Schemas.Groups.binding ns u.frame)) : Generated x := by
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨field,hit,rfl⟩ := List.mem_map.mp m
  have frame := (selected.original c).1.ready
  exact Schemas.Groups.generated ns u.frame selected.clear (frame.fields _ hit)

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

private theorem kept {fs : Vive.Frontend.Layouts.Scope} (c : Collection ms fs.layouts) (plain : fs.roles = [])
    (t : Item fs ns x ys) : Preserved [x] ys := by
  rcases t with ⟨u,sel,rfl⟩ | ⟨off,rfl⟩
  · have mark := Schemas.bound_marker.mp sel.marker
    have no : ¬Call.grant x := by
      change x.toList.head? = some '%' at mark
      unfold Call.grant; rw [mark]; decide
    simp only [Vive.Frontend.Layouts.Scope.place,plain,List.isEmpty_nil,↓reduceIte]
    refine ⟨?_,fun _ m => .inr (terms c sel m)⟩
    simp only [Call.grants,List.filter_cons,no,Bool.false_eq_true,if_false,List.filter_nil,List.filter_eq_nil_iff]
    exact fun _ m => generated (terms c sel m)
  · rw [Schemas.bound_literal (mt Schemas.bound_marker.mpr off)]
    exact .refl _

theorem groups {fs : Vive.Frontend.Layouts.Scope} (c : Collection ms fs.layouts) (plain : fs.roles = [])
    (arg : Layouts.Segments (Item fs ns) xs ys) : Preserved xs ys := by
  obtain ⟨blocks,s,rfl⟩ := arg
  induction s with
  | nil => exact .refl _
  | cons part _ ih => exact (kept c plain part).append ih

theorem Preserved.excludes (h : Preserved xs ys) (ok : ∀ x, Generated x → x ≠ s) (no : s ∉ xs) : s ∉ ys :=
  fun m => (h.member s m).elim no (fun hit => ok s hit rfl)

theorem Preserved.needs (h : Preserved xs ys) (need : Needed ys) : Needed xs := by
  obtain ⟨s,hit,extent⟩ := need
  rcases h.member s hit with hit|hit
  · exact ⟨s,hit,extent⟩
  · exact ((punctuation hit).2.2 extent).elim

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
