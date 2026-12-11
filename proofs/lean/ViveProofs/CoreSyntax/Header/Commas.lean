-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Order
import ViveProofs.Text.Cursor

/-! Only commas outside angle brackets delimit a group. Every original
    word, including its internal type whitespace, is recoverable. -/
namespace ViveProofs.CoreSyntax.Header
open Vive.Source.Signature (groupWords)

namespace Commas

def depth (n : Nat) (c : Char) := if c = '<' then n+1 else if c = '>' then n-1 else n

inductive Chunk : Nat → List Char → Nat → Prop
  | done : Chunk n [] n
  | more (keep : c ≠ ',' ∨ n ≠ 0) (tail : Chunk (depth n c) cs k) : Chunk n (c :: cs) k

def spelling (cs : List Char) := if cs = [] then [] else [String.mk cs]

inductive Pieces : Nat → List Char → List Char → List String → Prop
  | last (part : Chunk n cs k) : Pieces n prev cs (spelling (prev ++ cs))
  | cut (part : Chunk n cs 0) (tail : Pieces 0 [] rest ws) :
      Pieces n prev (cs ++ ',' :: rest) (spelling (prev ++ cs) ++ "," :: ws)

private theorem emit (w : String) : groupWords.emit w rest = spelling w.toList ++ rest := by
  by_cases h : w.toList = []
  · have empty : w.isEmpty := by cases eq : w.isEmpty <;> simp_all [Text.filled]
    simp only [groupWords.emit,spelling,empty,h,if_true,List.nil_append]
  · simp only [groupWords.emit,spelling,h,(Text.filled w).mpr h,Bool.false_eq_true,if_false]; rfl

private theorem Chunk.advance (h : Chunk n cs k) (w : String) :
    groupWords.scan n w (cs ++ rest) = groupWords.scan k (String.mk (w.toList ++ cs)) rest := by
  induction h generalizing w with
  | done => simp
  | @more c _ _ _ keep _ ih =>
    simp only [List.cons_append,groupWords.scan,Bool.and_eq_true,beq_iff_eq]
    rw [if_neg (by rcases keep with h | h <;> simp [h])]
    simpa [depth,String.push,String.toList] using ih (w.push c)

private theorem Pieces.read (h : Pieces n prev cs ws) : groupWords.scan n (String.mk prev) cs = ws := by
  induction h with
  | @last _ _ _ prev part =>
    have step := part.advance (rest := []) (String.mk prev)
    simpa [groupWords.scan,emit] using step
  | cut part _ ih => rw [part.advance]; simp [groupWords.scan,emit,ih]

private theorem Pieces.step (keep : c ≠ ',' ∨ n ≠ 0) (h : Pieces (depth n c) (prev ++ [c]) cs ws) :
    Pieces n prev (c :: cs) ws := by
  cases h with
  | last part => simpa using Pieces.last (prev := prev) (.more keep part)
  | cut part tail => simpa using Pieces.cut (prev := prev) (.more keep part) tail

private theorem sound (cs : List Char) (w : String) (n : Nat) :
    Pieces n w.toList cs (groupWords.scan n w cs) := by
  induction cs generalizing n w with
  | nil => simpa [groupWords.scan,emit] using Pieces.last (prev := w.toList) (Chunk.done (n := n))
  | cons c cs ih =>
    simp only [groupWords.scan,Bool.and_eq_true,beq_iff_eq]
    by_cases cut : c = ',' ∧ n = 0
    · rcases cut with ⟨rfl,rfl⟩
      simpa [emit] using Pieces.cut (prev := w.toList) .done (ih "" 0)
    · rw [if_neg cut]
      exact (ih (w.push c) (depth n c)).step (by by_cases eq : c = ',' <;> simp_all)

def Split (w : String) (ps : List String) :=
  if ',' ∈ w.toList then Pieces 0 [] w.toList ps else ps = [w]

theorem split_iff : Split w ps ↔ groupWords w = ps := by
  unfold Split groupWords
  simp only [Text.contains_iff]
  split
  · exact ⟨Pieces.read,fun eq => eq ▸ sound _ "" 0⟩
  · exact eq_comm

theorem words_iff : Layouts.Segments Split ws xs ↔ ws.flatMap groupWords = xs := by
  constructor
  · rintro ⟨_,parts,rfl⟩
    induction parts with
    | nil => rfl
    | cons head _ ih => simp [split_iff.mp head,ih]
  · rintro rfl
    exact ⟨_,Layouts.Matches.map (fun _ => split_iff.mpr rfl) ws,rfl⟩

theorem restore (w : String) : (groupWords w).flatMap String.toList = w.toList := by
  have literal (cs) : (spelling cs).flatMap String.toList = cs := by
    unfold spelling; split <;> simp_all
  have whole {n prev cs ps} (p : Pieces n prev cs ps) : ps.flatMap String.toList = prev ++ cs := by
    induction p with
    | last => exact literal _
    | cut _ _ ih => simp [literal,ih]
  have p := split_iff.mpr (Eq.refl (groupWords w))
  unfold Split at p
  split at p
  · exact whole p
  · simp [p]

end Commas
end ViveProofs.CoreSyntax.Header
