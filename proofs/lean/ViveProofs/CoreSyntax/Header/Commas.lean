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

private theorem emit (w : String) : (groupWords.emit w rev).reverse = rev.reverse ++ spelling w.toList := by
  by_cases h : w.toList = []
  · have empty : w.isEmpty := by cases eq : w.isEmpty <;> simp_all [Text.filled]
    simp only [groupWords.emit,spelling,empty,h,if_true,List.append_nil]
  · simp only [groupWords.emit,spelling,h,(Text.filled w).mpr h,Bool.false_eq_true,if_false,List.reverse_cons]; rfl

private theorem Chunk.advance (h : Chunk n cs k) (w : String) :
    groupWords.scan n w (cs ++ rest) rev = groupWords.scan k (String.mk (w.toList ++ cs)) rest rev := by
  induction h generalizing w with
  | done => simp
  | @more c _ _ _ keep _ ih =>
    simp only [List.cons_append,groupWords.scan,Bool.and_eq_true,beq_iff_eq]
    rw [if_neg (by rcases keep with h | h <;> simp [h])]
    simpa [depth,String.push,String.toList] using ih (w.push c)

private theorem Pieces.read (h : Pieces n prev cs ws) (rev : List String) :
    groupWords.scan n (String.mk prev) cs rev = rev.reverse ++ ws := by
  induction h generalizing rev with
  | @last _ _ _ prev part =>
    have step := part.advance (rest := []) (rev := rev) (String.mk prev)
    simpa [groupWords.scan,emit] using step
  | cut part _ ih => rw [part.advance]; simp [groupWords.scan,emit,ih]

private theorem Pieces.step (keep : c ≠ ',' ∨ n ≠ 0) (h : Pieces (depth n c) (prev ++ [c]) cs ws) :
    Pieces n prev (c :: cs) ws := by
  cases h with
  | last part => simpa using Pieces.last (prev := prev) (.more keep part)
  | cut part tail => simpa using Pieces.cut (prev := prev) (.more keep part) tail

private theorem pieces (cs prev : List Char) (n : Nat) : ∃ ws, Pieces n prev cs ws := by
  induction cs generalizing n prev with
  | nil => exact ⟨_,.last .done⟩
  | cons c cs ih =>
    by_cases cut : c = ',' ∧ n = 0
    · rcases cut with ⟨rfl,rfl⟩
      obtain ⟨_,tail⟩ := ih [] 0
      exact ⟨_,.cut .done tail⟩
    · obtain ⟨_,tail⟩ := ih (prev ++ [c]) (depth n c)
      exact ⟨_,tail.step (by by_cases eq : c = ',' <;> simp_all)⟩

def Split (w : String) (ps : List String) :=
  if ',' ∈ w.toList then Pieces 0 [] w.toList ps else ps = [w]

theorem split_iff : Split w ps ↔ groupWords w = ps := by
  unfold Split groupWords
  simp only [Text.contains_iff]
  split
  · refine ⟨fun p => p.read [], ?_⟩
    intro eq
    obtain ⟨_,h⟩ := pieces w.toList [] 0
    exact (h.read []).symm.trans eq ▸ h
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
