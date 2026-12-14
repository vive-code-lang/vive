-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout.Bounds

/-! After the opening bracket the complete lexical payload
    appears between two boundary markers. The empty payload
    consumes one boundary shared by both delimiters. -/
namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

namespace Brackets

private theorem withinPlain (h : Plain t) : within (.table d) t = .table d := by
  simp [within,h.1,h.2]

private theorem adjacent {a b : Token} (left : a.text ≠ "[") (plain : Plain b) :
    tableLines (.table d) a (b::bs) = b :: tableLines (.table d) b bs := by
  simp [tableLines,withinPlain plain,gap,boundary,left,plain.2]

private theorem beforeOpen {l : Token} (ok : ∀ x ∈ head::pre, Plain x) (left : l.text = "[") :
    tableLines (.table 0) head (pre ++ l :: tail) = pre ++ l :: tableLines (.table 1) l tail := by
  induction pre generalizing head with
  | nil =>
    simp [tableLines,gap,within,left]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.cons_append,adjacent first.1 (rest x (.head _)),ih rest]
    rfl

private theorem through {r : Token} (ok : ∀ x ∈ head::xs, Plain x) (close : r.text = "]")
    (before_ : ∀ x ∈ head::xs, x.line < r.line) :
    tableLines (.table 1) head (xs ++ [r]) = xs ++ [newline (head::xs).getLast!,r] := by
  induction xs generalizing head with
  | nil => simp [tableLines,Nat.ne_of_lt (before_ head (.head _)),gap,boundary,close]
  | cons t ts ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.cons_append,adjacent first.1 (rest t (.head _)),ih rest (List.forall_mem_cons.mp before_).2]
    simp

private theorem afterOpen {l r : Token} (ok : ∀ x ∈ xs, Plain x) (left : l.text = "[") (close : r.text = "]")
    (later : ∀ x ∈ xs ++ [r], l.line < x.line) (before_ : ∀ x ∈ xs, x.line < r.line) :
    tableLines (.table 1) l (xs++[r]) = newline l :: (xs ++ suffix xs ++ [r]) := by
  cases xs with
  | nil => simp [tableLines,Nat.ne_of_lt (later r (.head _)),gap,boundary,left,suffix]
  | cons x xs =>
    rw [List.cons_append,tableLines,if_neg (Nat.ne_of_lt (later x (.head _))),withinPlain (ok x (.head _)),through ok close before_]
    simp [gap,boundary,left,suffix]

theorem Bounds.layout {p : Brackets} (h : Bounds p) :
    p.first :: tableLines (.table 0) p.first (p.before ++ p.left :: (p.body ++ [p.right])) ++ [newline p.right] = p.placed := by
  rw [beforeOpen h.pre h.left,afterOpen h.body h.left h.right h.open_ h.close_]
  rfl

private theorem plainItems (ok : ∀ t ∈ xs, Plain t) (tail : TableItems d rest) :
    TableItems d (xs ++ rest) := by
  induction xs with
  | nil => exact tail
  | cons x xs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp ok
    exact .cons (withinPlain first) (ih more)

/-- A matching table can precede any suffix laid out at the opening levels. -/
theorem resume (sorted : Sorted (x :: (xs ++ [r]))) (plain : Unmarked (xs++[r]))
    (inside : TableItems d xs) (closed : r.text = "]") (more : Rows r levels (.row 0) rest out) :
    Rows x levels (.table d) (xs++r::rest) (tableLines (.table d) x (xs++[r]) ++ out) := by
  induction inside generalizing x with
  | done =>
    have sub : Rows r levels (within (.table 1) r) rest out := by simpa [within,closed] using more
    have no := plain r (.head _)
    have le := (List.pairwise_cons.mp sorted).1 r (.head _)
    by_cases same : x.line = r.line
    · simp only [List.nil_append,tableLines,if_pos same,List.cons_append]
      exact .same no same sub
    · simp only [List.nil_append,tableLines,if_neg same,List.append_assoc,List.cons_append]
      exact .continued no (Nat.lt_of_le_of_ne le same) (by decide) sub
  | @cons d y e ys step _ ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have le := first y (.head _)
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp plain
    have sub := ih rest tail
    rw [←step] at sub
    simp only [List.cons_append,tableLines]
    by_cases same : x.line = y.line
    · rw [if_pos same]; exact .same ok same sub
    · rw [if_neg same,List.append_assoc]
      exact .continued ok (Nat.lt_of_le_of_ne le same) (by simp [Mode.complete]) sub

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
  have inner : TableItems 0 pre := by
    apply plainItems (fun t mem => h.pre t (.tail _ mem))
    apply TableItems.cons (e := 1) (by simp [within,h.left])
    simpa using plainItems h.body .done
  have run := resume sorted others inner h.right (.done (levels := [1]))
  have armed : tableStart p.first (pre++[p.right]) := by simpa [pre] using h.start
  have startMode : enter p.first (pre++[p.right]) = .table 0 := by simp [enter,armed]
  have start := Valid.start (xs := pre ++ [p.right]) fst shift (by rw [startMode]; exact run)
  rw [←h.layout]
  simpa [pre] using start

end Brackets

end ViveProofs.Grammar.Layout
