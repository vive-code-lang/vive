-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Angles
import ViveProofs.Grammar.Chart.Paths

/-! A raw token contributes one graph edge. A right shift contributes a
    second path via an intermediate position. Complete paths correspond
    exactly to the ways of splitting pairs of type closers. -/
namespace ViveProofs.Grammar.Angles
open Vive.Surface (Token)

private def add (edges : Steps Mark) (t : Token) : Steps Mark :=
  let i := edges.size
  if t.text == ">>" then
    (edges.push [(i+2, .raw t), (i+1, .first t)]).push [(i+2, .second t)]
  else edges.push [(i+1, .raw t)]

def choices (tokens : List Token) : Steps Mark := tokens.foldl add #[]

private inductive Built (steps : Steps Mark) : Nat → List Token → Prop where
  | last : Built steps steps.size []
  | one (plain : t.text ≠ ">>") (row : steps[i]? = some [(i+1, .raw t)])
      (tail : Built steps (i+1) ts) : Built steps i (t::ts)
  | pair (spelling : t.text = ">>") (row : steps[i]? = some [(i+2, .raw t), (i+1, .first t)])
      (second : steps[i+1]? = some [(i+2, .second t)])
      (tail : Built steps (i+2) ts) : Built steps i (t::ts)

private theorem preserved {i : Nat} {s : Steps Mark} (h : s[i]? = some row) (ts : List Token) :
    (ts.foldl add s)[i]? = some row := by
  induction ts generalizing s with
  | nil => exact h
  | cons t ts ih =>
    rw [List.foldl_cons]
    apply ih
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp h
    unfold add
    dsimp only
    split <;> simp [Array.getElem?_push, h, Nat.ne_of_lt lt, show i ≠ s.size+1 by omega]

private theorem built (ts : List Token) (s : Steps Mark) : Built (ts.foldl add s) s.size ts := by
  induction ts generalizing s with
  | nil => exact .last
  | cons t ts ih =>
    have tail := ih (add s t)
    rw [List.foldl_cons]
    by_cases h : t.text = ">>"
    · have sz : (add s t).size = s.size+2 := by simp [add,h]
      exact .pair h (preserved (by simp [add,h,Array.getElem?_push]) ts)
        (preserved (by simp [add,h, Array.getElem_push]) ts) (sz ▸ tail)
    · have sz : (add s t).size = s.size+1 := by simp [add,h]
      exact .one h (preserved (by simp [add,h]) ts) (sz ▸ tail)

private theorem edge {steps : Steps Mark} (row : steps[i]? = some xs)
    (p : Path steps i marks steps.size) :
    ∃ m ms j, marks = m :: ms ∧ (j,m) ∈ xs ∧ Path steps j ms steps.size := by
  cases p with
  | nil => simp at row
  | cons first tail => exact ⟨_,_,_,rfl,by simpa [row] using first,tail⟩

private theorem Built.expands (b : Built steps i raw) (p : Path steps i marks steps.size) :
    Expansion raw marks := by
  induction b generalizing marks with
  | last =>
    cases p with
    | nil => exact .nil
    | cons e _ => simp at e
  | one _ row _ ih =>
    obtain ⟨_,_,_,rfl,hit,tail⟩ := edge row p
    cases List.mem_singleton.mp hit
    exact .keep (ih tail)
  | pair paired row second _ ih =>
    obtain ⟨_,_,_,rfl,hit,tail⟩ := edge row p
    rcases List.mem_cons.mp hit with eq | eq
    · cases eq
      exact .keep (ih tail)
    · cases List.mem_singleton.mp eq
      obtain ⟨_,_,_,rfl,hitSecond,later⟩ := edge second tail
      cases List.mem_singleton.mp hitSecond
      exact .split paired (ih later)

private theorem Built.path (b : Built steps i raw) (e : Expansion raw marks) : Path steps i marks steps.size := by
  induction b generalizing marks with
  | last => cases e; exact .nil
  | one plain row _ ih =>
    cases e with
    | keep tail => exact .cons (by simp [row]) (ih tail)
    | split h => contradiction
  | pair _ row second _ ih =>
    cases e with
    | keep tail => exact .cons (by simp [row]) (ih tail)
    | split _ tail =>
      have next := Path.cons (show (_, _) ∈ steps[_]?.getD [] from by rw [second]; exact List.mem_cons_self) (ih tail)
      exact .cons (by simp [row]) next

theorem choices_iff (raw : List Token) :
    Path (choices raw) 0 marks (choices raw).size ↔ Expansion raw marks :=
  ⟨(built raw #[]).expands, (built raw #[]).path⟩

end ViveProofs.Grammar.Angles
