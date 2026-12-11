-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Tree

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

inductive Exit where
  | next
  | returned
  | break_
  | continue_
  deriving DecidableEq

abbrev Names := List String

/-- Finite lexical control paths. The list contains exactly the
    names consumed by await, in their order on this path. -/
abbrev Paths := Names → Exit → Prop

def step (names : Names) (exit : Exit) : Paths := fun xs stop => names = xs ∧ exit = stop

abbrev idle : Paths := step [] .next
abbrev return_ : Paths := step [] .returned
abbrev take (name : String) : Paths := step [name] .next

def followed (a b : Paths) : Paths := fun ns e =>
  (e ≠ .next ∧ a ns e) ∨ ∃ xs ys, ns = xs ++ ys ∧ a xs .next ∧ b ys e

def either (a b : Paths) : Paths := fun ns e => a ns e ∨ b ns e

def choice (arms : List Paths) : Paths := fun ns e => ∃ arm ∈ arms, arm ns e

def sequence : List Paths → Paths
  | [] => idle
  | head :: rest => followed head (sequence rest)

def continues (p : Paths) := ∃ names, p names .next

/-- Branching abstracts the result of the condition. Each loop
    iteration consults the condition, and a break exits the loop.
    A continuing path may take an arbitrary finite number of turns. -/
inductive Loop (condition body : Paths) : Names → Exit → Prop where
  | exit (test : condition ns .next) : Loop condition body ns .next
  | finish (ran : followed condition body ns .returned) : Loop condition body ns .returned
  | break_ (ran : followed condition body ns .break_) : Loop condition body ns .next
  | more (ran : followed condition body ns e) (again : e = .next ∨ e = .continue_)
      (rest : Loop condition body xs result) : Loop condition body (ns ++ xs) result

/-- A nested scope checks and consumes its own observations.
    Its exit is visible to the surrounding control path. -/
def enclosed (body : Paths) : Paths := fun ns e => ns = [] ∧ (e = .returned ∨ ∃ xs, body xs e)

@[simp] theorem before_idle : followed idle p = p := by
  funext ns e
  apply propext
  constructor
  · rintro (⟨no,_,rfl⟩ | ⟨_,_,rfl,⟨rfl,_⟩,got⟩)
    · contradiction
    · exact got
  · intro h
    exact .inr ⟨[],_,rfl,⟨rfl,rfl⟩,h⟩

@[simp] theorem after_idle : followed p idle = p := by
  funext ns e
  apply propext
  constructor
  · rintro (⟨_,got⟩ | ⟨_,_,rfl,got,rfl,rfl⟩)
    · exact got
    · simpa
  · intro h
    by_cases next : e = .next
    · subst e
      exact .inr ⟨ns,[],(List.append_nil ns).symm,h,rfl,rfl⟩
    · exact .inl ⟨next,h⟩

theorem followed_assoc : followed (followed a b) c = followed a (followed b c) := by
  funext ns e
  apply propext
  constructor
  · rintro (⟨no,⟨_,got⟩ | ⟨x,y,rfl,first,next⟩⟩ | ⟨_,z,rfl,⟨bad,_⟩ | ⟨x,y,rfl,first,next⟩,last⟩)
    · exact .inl ⟨no,got⟩
    · exact .inr ⟨x,y,rfl,first,.inl ⟨no,next⟩⟩
    · contradiction
    · exact .inr ⟨x,y++z,List.append_assoc ..,first,.inr ⟨y,z,rfl,next,last⟩⟩
  · rintro (⟨no,got⟩ | ⟨x,_,rfl,first,⟨no,next⟩ | ⟨y,z,rfl,next,last⟩⟩)
    · exact .inl ⟨no,.inl ⟨no,got⟩⟩
    · exact .inl ⟨no,.inr ⟨x,_,rfl,first,next⟩⟩
    · exact .inr ⟨x++y,z,(List.append_assoc ..).symm,.inr ⟨x,y,rfl,first,next⟩,last⟩

theorem sequence_append : sequence (xs ++ ys) = followed (sequence xs) (sequence ys) := by
  induction xs <;> simp [sequence, *, followed_assoc]

@[simp] theorem continues_followed : continues (followed a b) ↔ continues a ∧ continues b := by
  constructor
  · rintro ⟨_,⟨bad,_⟩ | ⟨xs,ys,rfl,x,y⟩⟩
    · contradiction
    · exact ⟨⟨xs,x⟩,⟨ys,y⟩⟩
  · rintro ⟨⟨xs,x⟩,⟨ys,y⟩⟩
    exact ⟨_,.inr ⟨xs,ys,rfl,x,y⟩⟩

end ViveProofs.Scheduling.Scope.Usage
