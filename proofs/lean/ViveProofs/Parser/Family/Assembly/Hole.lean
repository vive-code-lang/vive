-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Render
import ViveProofs.Grammar.Identifier
import ViveProofs.Diagnostics.Substitution.Tokens

/-! In explicitly interpolated assembly the only placeholder is
    a complete braced ASCII identifier. Braces enclosing other
    text remain ordinary characters. -/
namespace ViveProofs.Parser.Family
open Diagnostics.Substitution (identifier)
open Grammar.Lexical (Name name_iff)

namespace Assembly

def braces (name : String) := '{' :: name.toList ++ ['}']

def Hole (input : List Char) (name : String) (rest : List Char) := Name name ∧ input = braces name ++ rest

def probe : List Char → Option String
  | [] => none
  | c::cs =>
    let word := String.mk (cs.takeWhile identifier)
    if c == '{' && (cs.dropWhile identifier).head? == some '}' && Vive.Identifier.valid word then some word else none

private theorem chars {name : String} (h : Name name) : ∀ c ∈ name.toList, identifier c := by
  rcases name with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  · have first := (Grammar.Lexical.initial_iff c).mpr h.1
    have tail := h.2
    intro a m
    rcases List.mem_cons.mp m with rfl | mem
    · rcases Bool.or_eq_true_iff.mp first with f | f <;> simp [identifier,Char.isAlphanum,f]
    · have more := (Grammar.Lexical.subsequent_iff a false).mpr (tail a mem)
      simpa [identifier] using more

theorem probe_iff : probe input = some name ↔ ∃ rest, Hole input name rest := by
  constructor
  · intro found
    cases input with
    | nil => cases found
    | cons c cs =>
      unfold probe at found
      dsimp only at found
      split at found
      next yes =>
        simp only [Bool.and_eq_true,beq_iff_eq] at yes
        obtain ⟨⟨rfl,end_⟩,valid⟩ := yes
        obtain ⟨tail,close⟩ := List.head?_eq_some_iff.mp end_
        cases found
        refine ⟨tail,(name_iff _).mp valid,?_⟩
        simp [braces,←close]
      next => cases found
  · rintro ⟨tail,valid,rfl⟩
    have no : identifier '}' = false := by decide
    have one := chars valid
    have eq : (name.toList ++ '}' :: tail).takeWhile identifier = name.toList := by
      rw [List.takeWhile_append_of_pos one]
      simp [no]
    have after_ : (name.toList ++ '}' :: tail).dropWhile identifier = '}' :: tail := by
      rw [List.dropWhile_append_of_pos one]
      simp [no]
    simp only [braces,List.cons_append,List.append_assoc,List.nil_append,probe,after_,eq]
    simp [(name_iff _).mpr valid]

theorem Hole.unique (x : Hole src a xs) (y : Hole src b ys) : a = b ∧ xs = ys := by
  have := Option.some.inj ((probe_iff.mpr ⟨xs,x⟩).symm.trans (probe_iff.mpr ⟨ys,y⟩))
  subst b
  exact ⟨rfl,List.append_cancel_left (x.2.symm.trans y.2)⟩

end Assembly

end ViveProofs.Parser.Family
