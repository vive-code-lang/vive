-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Position

/-! A line comment ends before the next line feed. A block comment ends
    at its first star-slash pair, including when its body contains another
    opener. The scanner advances by Unicode scalars inside both. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Site)
open Vive.Surface.Lexer

def linePosition (line : Nat) (p : Offset start × Nat) : Nat × Site :=
  (p.1.val, .atPosition line p.2)

theorem lineEnd_longest (i : Offset start) (h : Suffix s i.val cs) (line col : Nat) :
    Consumed SingleLine cs i.val (.atPosition line col) (linePosition line (lineEnd s i col)) := by
  induction cs generalizing i col with
  | nil =>
    rw [lineEnd, dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _)]
    exact ⟨[], [], Longest.empty (by simp [SingleLine, Run]), rfl⟩
  | cons c cs ih =>
    rw [lineEnd, dif_pos h.inside, h.getByte]
    simp only [beq_iff_eq, lead_eq (d := '\n') (by decide)]
    split
    · rename_i eq
      subst c
      exact ⟨[], _, Run.stop (by simp), rfl⟩
    · rename_i ne
      have next := ih (i.next s) h.next_tail (col+1)
      have take : Consumed SingleLine cs (i.val + c.utf8Size) (tick (.atPosition line col) c)
          (linePosition line (lineEnd s (i.next s) (col+1))) := by
        simpa only [tick, if_neg ne, Site.atPosition, Offset.next, h.next] using next
      exact take.prepend (fun _ _ _ => by simp [SingleLine, Run, ne])

private def closing (c : Char) (cs : List Char) := c = '*' ∧ cs.head? = some '/'

/-- Body of a non-nested block comment through the closing delimiter. -/
inductive ThroughBlock : Spelling
  | endMark : ThroughBlock ['*', '/']
  | more (body : ¬closing c cs) (rest : ThroughBlock cs) : ThroughBlock (c :: cs)

theorem ThroughBlock.not_nil : ¬ThroughBlock [] := by intro h; cases h

private theorem closing_append (h : closing c xs) : closing c (xs ++ ys) := by
  cases xs with
  | nil => simp [closing] at h
  | cons _ _ => exact h

private theorem body_iff (no : ¬closing c cs) (eq : cs = w ++ r) :
    ThroughBlock (c :: w) ↔ ThroughBlock w := by
  have miss : ¬closing c w := fun h => no (eq.symm ▸ closing_append h)
  constructor
  · intro h
    cases h with
    | endMark => exact (miss ⟨rfl, rfl⟩).elim
    | more _ next => exact next
  · exact .more miss

private theorem close_longest : Longest ThroughBlock ('*' :: '/' :: rest) ['*','/'] rest := by
  refine ⟨rfl, .endMark, ?_⟩
  intro w r split valid
  cases valid with
  | endMark => exact Nat.le_refl _
  | @more c cs miss _ =>
    obtain ⟨rfl, eq⟩ := List.cons.inj split
    cases cs with
    | nil => simp
    | cons b _ =>
      cases (List.cons.inj eq).1
      exact (miss ⟨rfl, rfl⟩).elim

def blockPosition (p : Offset start × Nat × Nat) : Nat × Site :=
  (p.1.val, .atPosition p.2.1 p.2.2)

/-- The block reader either reaches the closing delimiter at the specified
    byte and scalar coordinates or establishes the absence of any ending. -/
theorem blockEnd_spec (i : Offset start) (h : Suffix s i.val cs) (line col : Nat) :
    Delimited ThroughBlock cs i.val (.atPosition line col)
      ((blockEnd s i line col).map blockPosition) := by
  induction cs generalizing i line col with
  | nil =>
    rw [blockEnd, dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _)]
    rintro (_ | ⟨_, _⟩) _ eq valid
    · exact ThroughBlock.not_nil valid
    · cases eq
  | cons c cs ih =>
    have close := h.pair_eq (a := '*') (b := '/') (by decide) (by decide) (by decide)
    rw [blockEnd, dif_pos h.inside, h.getByte]
    dsimp only
    simp only [close, beq_iff_eq, lead_eq (d := '\n') (by decide)]
    split
    · rename_i hit
      obtain ⟨rfl, slash⟩ := hit
      cases cs with
      | nil => contradiction
      | cons b rest =>
        cases Option.some.inj slash
        exact ⟨_, _, close_longest, rfl⟩
    · rename_i miss
      split
      · rename_i eq
        subst c
        have next := ih (i.add 1) (h.forward (by decide)) (line+1) 1
        apply Delimited.prepend (form := ThroughBlock) _ ThroughBlock.not_nil (fun _ _ eq => body_iff miss eq)
        exact next
      · rename_i ne
        have next := ih (i.next s) h.next_tail line (col+1)
        apply Delimited.prepend (form := ThroughBlock) _ ThroughBlock.not_nil (fun _ _ eq => body_iff miss eq)
        simpa only [tick, if_neg ne, Site.atPosition, Offset.next, h.next] using next

end ViveProofs.Grammar.Lexer
