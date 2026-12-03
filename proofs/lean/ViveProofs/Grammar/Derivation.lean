-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Token-level EBNF semantics. The rules and vocabulary are parameters,
so a derivation refers to the actual production table and input tokens.
A search procedure proposes the choices of branches and repetitions. The
checker follows them directly, consuming tokens only at terminal leaves. -/

namespace ViveProofs.Grammar

/-- An expression on the right-hand side of an EBNF production. -/
inductive Rule where
  | literal (text : String)
  | token (kind : String)
  | ref (name : String)
  | seq (left right : Rule)
  | alt (left right : Rule)
  | optional (body : Rule)
  | many (body : Rule)
  deriving Repr, BEq, DecidableEq, Hashable

abbrev Rules := List (String × Rule)

structure Vocabulary (α : Type) where
  literal : String → α → Bool
  token : String → α → Bool

/-- Choices for a single finite derivation. A leaf takes its value from
the input token stream. References are resolved by the grammar. -/
inductive Tree where
  | leaf
  | ref (body : Tree)
  | seq (left right : Tree)
  | left (body : Tree)
  | right (body : Tree)
  | empty
  | some (body : Tree)
  | more (body rest : Tree)
  deriving Repr

variable {α : Type}

/-- The language of a production, including recursive references. -/
inductive Derives (g : Rules) (v : Vocabulary α) : Rule → List α → Prop
  | literal (h : v.literal text x) : Derives g v (.literal text) [x]
  | token (h : v.token kind x) : Derives g v (.token kind) [x]
  | ref (h : g.lookup name = some body) (d : Derives g v body xs) :
      Derives g v (.ref name) xs
  | seq (l : Derives g v a xs) (r : Derives g v b ys) : Derives g v (.seq a b) (xs ++ ys)
  | left (l : Derives g v a xs) : Derives g v (.alt a b) xs
  | right (r : Derives g v b xs) : Derives g v (.alt a b) xs
  | absent : Derives g v (.optional a) []
  | present (d : Derives g v a xs) : Derives g v (.optional a) xs
  | nil : Derives g v (.many a) []
  | more (d : Derives g v a xs) (ds : Derives g v (.many a) ys) :
      Derives g v (.many a) (xs ++ ys)

/-- Consume a tree from the front of a token stream, leaving the unused suffix. -/
def consume (g : Rules) (v : Vocabulary α) : Tree → Rule → List α → Option (List α)
  | .leaf, .literal text, x :: xs => if v.literal text x then some xs else none
  | .leaf, .token kind, x :: xs => if v.token kind x then some xs else none
  | .ref t, .ref name, xs => (g.lookup name).bind fun r => consume g v t r xs
  | .seq l r, .seq a b, xs => (consume g v l a xs).bind (consume g v r b)
  | .left t, .alt a _, xs => consume g v t a xs
  | .right t, .alt _ b, xs => consume g v t b xs
  | .empty, .optional _, xs | .empty, .many _, xs => some xs
  | .some t, .optional a, xs => consume g v t a xs
  | .more t rest, .many a, xs => (consume g v t a xs).bind (consume g v rest (.many a))
  | _, _, _ => none

/-- Check the entire token stream against one proposed derivation. -/
def check (g : Rules) (v : Vocabulary α) (r : Rule) (xs : List α) (t : Tree) : Bool :=
  (consume g v t r xs).any List.isEmpty

variable {g : Rules} {v : Vocabulary α}

private theorem consume_sound (h : consume g v t r xs = some zs) :
    ∃ ys, Derives g v r ys ∧ xs = ys ++ zs := by
  induction t generalizing r xs zs with
  | leaf =>
    cases xs <;> cases r <;> simp [consume] at h
    · exact ⟨_, .literal h.1, by simp [h.2]⟩
    · exact ⟨_, .token h.1, by simp [h.2]⟩
  | ref t ih =>
    cases r <;> simp [consume, Option.bind_eq_some] at h
    obtain ⟨_, found, ran⟩ := h
    obtain ⟨_, d, eq⟩ := ih ran
    exact ⟨_, .ref found d, eq⟩
  | seq l right hl hr =>
    cases r <;> simp [consume, Option.bind_eq_some] at h
    obtain ⟨_, before, after⟩ := h
    obtain ⟨_, a, rfl⟩ := hl before
    obtain ⟨_, b, rfl⟩ := hr after
    exact ⟨_, .seq a b, (List.append_assoc ..).symm⟩
  | left t ih =>
    cases r <;> simp [consume] at h
    obtain ⟨_, d, eq⟩ := ih h
    exact ⟨_, .left d, eq⟩
  | right t ih =>
    cases r <;> simp [consume] at h
    obtain ⟨_, d, eq⟩ := ih h
    exact ⟨_, .right d, eq⟩
  | empty =>
    cases r <;> simp [consume] at h
    · exact ⟨[], .absent, h⟩
    · exact ⟨[], .nil, h⟩
  | some t ih =>
    cases r <;> simp [consume] at h
    obtain ⟨_, d, eq⟩ := ih h
    exact ⟨_, .present d, eq⟩
  | more l tail hl hr =>
    cases r <;> simp [consume, Option.bind_eq_some] at h
    obtain ⟨_, before, after⟩ := h
    obtain ⟨_, a, rfl⟩ := hl before
    obtain ⟨_, b, rfl⟩ := hr after
    exact ⟨_, .more a b, (List.append_assoc ..).symm⟩

private theorem consume_complete (d : Derives g v r xs) :
    ∃ t, ∀ zs, consume g v t r (xs ++ zs) = some zs := by
  induction d with
  | literal h | token h => exact ⟨.leaf, by simp [consume, h]⟩
  | ref h _ ih =>
    obtain ⟨t, ok⟩ := ih
    exact ⟨.ref t, by simp [consume, h, ok]⟩
  | seq _ _ hl hr =>
    obtain ⟨l, a⟩ := hl
    obtain ⟨r, b⟩ := hr
    exact ⟨.seq l r, by simp [consume, List.append_assoc, a, b]⟩
  | left _ ih =>
    obtain ⟨t, ok⟩ := ih
    exact ⟨.left t, ok⟩
  | right _ ih =>
    obtain ⟨t, ok⟩ := ih
    exact ⟨.right t, ok⟩
  | absent | nil => exact ⟨.empty, fun _ => rfl⟩
  | present _ ih =>
    obtain ⟨t, ok⟩ := ih
    exact ⟨.some t, ok⟩
  | more _ _ hl hr =>
    obtain ⟨l, a⟩ := hl
    obtain ⟨r, b⟩ := hr
    exact ⟨.more l r, by simp [consume, List.append_assoc, a, b]⟩

theorem check_sound (h : check g v r xs t) : Derives g v r xs := by
  cases eq : consume g v t r xs with
  | none => simp [check, eq] at h
  | some rest =>
    have done : rest = [] := by simpa [check, eq] using h
    obtain ⟨_, d, rfl⟩ := consume_sound eq
    simpa [done] using d

/-- Covers all finite derivations, including nullable and left-recursive
productions. Completeness quantifies over trees independently of the search
algorithm's traversal order. -/
theorem derives_iff : Derives g v r xs ↔ ∃ t, check g v r xs t := by
  constructor
  · intro d
    obtain ⟨t, ok⟩ := consume_complete d
    have done : consume g v t r xs = some [] := by simpa using ok []
    exact ⟨t, by simp [check, done]⟩
  · rintro ⟨_, h⟩
    exact check_sound h

end ViveProofs.Grammar
