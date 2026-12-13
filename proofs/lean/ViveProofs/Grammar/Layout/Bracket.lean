-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout.Bounds

/-! After the opening bracket the complete lexical payload
    appears between two boundary markers. The empty payload
    consumes one boundary shared by both delimiters. -/
namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

namespace Brackets

private theorem adjacent {a b : Token} (left : a.text ≠ "[") (right : b.text ≠ "]") :
    tableLines a (b::bs) = b :: tableLines b bs := by
  simp [tableLines,boundary,left,right]

private theorem beforeOpen {l : Token} (ok : ∀ x ∈ head::pre, Plain x) (left : l.text = "[") :
    tableLines head (pre ++ l :: tail) = pre ++ l :: tableLines l tail := by
  induction pre generalizing head with
  | nil =>
    exact adjacent (ok head (.head _)).1 (by simp [left])
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.cons_append,adjacent first.1 (rest x (.head _)).2,ih rest]
    rfl

private theorem through {r : Token} (ok : ∀ x ∈ head::xs, Plain x) (close : r.text = "]")
    (before_ : ∀ x ∈ head::xs, x.line < r.line) :
    tableLines head (xs ++ [r]) = xs ++ [newline (head::xs).getLast!,r] := by
  induction xs generalizing head with
  | nil => simp [tableLines,Nat.ne_of_lt (before_ head (.head _)),boundary,close]
  | cons t ts ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.cons_append,adjacent first.1 (rest t (.head _)).2,ih rest (List.forall_mem_cons.mp before_).2]
    simp

private theorem afterOpen {l r : Token} (ok : ∀ x ∈ xs, Plain x) (left : l.text = "[") (close : r.text = "]")
    (later : ∀ x ∈ xs ++ [r], l.line < x.line) (before_ : ∀ x ∈ xs, x.line < r.line) :
    tableLines l (xs++[r]) = newline l :: (xs ++ suffix xs ++ [r]) := by
  cases xs with
  | nil => simp [tableLines,Nat.ne_of_lt (later r (.head _)),boundary,left,suffix]
  | cons x xs =>
    rw [List.cons_append,tableLines,if_neg (Nat.ne_of_lt (later x (.head _))),through ok close before_]
    simp [boundary,left,suffix]

theorem Bounds.layout {p : Brackets} (h : Bounds p) :
    p.first :: tableLines p.first (p.before ++ p.left :: (p.body ++ [p.right])) ++ [newline p.right] = p.placed := by
  rw [beforeOpen h.pre h.left,afterOpen h.body h.left h.right h.open_ h.close_]
  rfl

private theorem complete (sorted : Sorted (x :: (xs ++ [r]))) (plain : Unmarked (xs++[r]))
    (inside : ∀ t ∈ xs, t.text ≠ "]") :
    Rows x [1] .table (xs++[r]) (tableLines x (xs++[r]) ++ [newline r]) := by
  induction xs generalizing x with
  | nil =>
    have no := plain r (.head _)
    have le := (List.pairwise_cons.mp sorted).1 r (.head _)
    by_cases same : x.line = r.line
    · simp only [List.nil_append,tableLines,if_pos same,List.cons_append]
      exact .same no same .done
    · simp only [List.nil_append,tableLines,if_neg same,List.append_assoc,List.cons_append]
      exact .continued no (Nat.lt_of_le_of_ne le same) (by decide) .done
  | cons y ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have le := first y (.head _)
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp plain
    obtain ⟨no,more⟩ := List.forall_mem_cons.mp inside
    have active : within [1] .table y = .table := by simp [within,no]
    have sub := ih rest tail more
    rw [←active] at sub
    rw [List.cons_append,tableLines]
    by_cases same : x.line = y.line
    · rw [if_pos same]; exact .same ok same sub
    · rw [if_neg same,List.append_assoc]
      exact .continued ok (Nat.lt_of_le_of_ne le same) (by decide) sub

theorem Bounds.valid {p : Brackets} (h : Bounds p) (sorted : Sorted p.raw) (unmarked : Unmarked p.raw) :
    Valid p.raw p.placed := by
  let pre := p.before ++ p.left :: p.body
  have input : p.raw = p.first :: (pre ++ [p.right]) := by simp [raw,lead,pre]
  rw [input] at sorted unmarked ⊢
  obtain ⟨fst,others⟩ := List.forall_mem_cons.mp unmarked
  have shift : Shift p.first [1] [] [1] := by
    apply Shift.align (k:=0)
    rw [h.margin]
    exact .here
  have inner : ∀ t ∈ pre, t.text ≠ "]" := by
    intro t mem
    rcases List.mem_append.mp mem with a|b
    · exact (h.pre _ (.tail _ a)).2
    · rcases List.mem_cons.mp b with rfl|b
      · simp [h.left]
      · exact (h.body _ b).2
  have run := complete sorted others inner
  have armed : tableStart p.first (pre++[p.right]) := by simpa [pre] using h.start
  have startMode : enter [1] p.first (pre++[p.right]) = .table := by simp [enter,armed]
  rw [←startMode] at run
  have start := Valid.start fst shift run
  rw [←h.layout]
  simpa [pre] using start

end Brackets

end ViveProofs.Grammar.Layout
