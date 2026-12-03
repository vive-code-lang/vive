-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total.Atoms

/-! A nonempty infix tail consumes its operator before reading
    the right operand. At a positive floor the terminal marker
    ends the tail. -/
namespace ViveProofs.Parser.Total
open Vive.Surface
open Vive.Surface.Parser (operators power membership)
open scoped Pass.Recursion

private def isMember (logical : Bool) (s : Cursor) := logical && (token s).text == "in"

private def rank (logical : Bool) (s : Cursor) :=
  if isMember logical s then 4 else power (token s).text

private def comparison (n : Nat) := n == 3 || n == 4

private theorem zero (s : Cursor) (logical) (eof : (token s).text = "<eof>") : rank logical s = 0 := by
  simp [rank,isMember,eof]
  decide

private theorem run (term : Terminal base.tokens) (read : Readers base) (before : Span base s)
    (logical) (m) (pos : 0 < m) (lhs seen) : Preserves (operators logical m lhs seen) s := by
  rw [operators]
  apply After.peek.start.bind
  intro op u hit
  obtain ⟨rfl,rfl⟩ := reads_peek.mp hit
  by_cases low : rank logical s < m
  · unfold rank isMember at low
    simp only [low,↓reduceIte]
    exact (After.pure lhs).start
  have live : (token s).text ≠ "<eof>" := fun eof => low (by rw [zero s logical eof]; exact pos)
  let power := rank logical s
  by_cases repeated : (comparison power && seen.contains power) = true
  · unfold rank isMember at low
    unfold comparison power rank isMember at repeated
    simp only [low,repeated,↓reduceIte,pure_bind]
    exact (After.syntaxError _ _).start
  unfold rank isMember at low
  unfold comparison power rank isMember at repeated
  simp only [low,repeated,Bool.false_eq_true,↓reduceIte,pure_bind]
  apply (After.discard _ After.take).start.bind
  intro _ u move
  have from_ := (Consumes.discard _ Consumes.take) _ _ _ move
  have inner := before.trans (Span.advance.trans from_)
  have go (q : Parse Expr) (right : Preserves q u) (put : Expr → Expr) (marks) :
      Preserves (q >>= fun x => operators logical m (put x) marks) u := by
    apply right.bind
    intro next v value
    have span := right.span value
    have smaller := (term.next before).smaller live (from_.trans span)
    exact run term read (inner.trans span) logical m pos (put next) marks
  by_cases mem : (logical && (token s).text == "in") = true
  all_goals simp only [mem,Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind]
  · exact go _ (After.membership term read _ _ u inner) id _
  · exact go _ (read.value _ (Nat.zero_lt_succ _) u inner) (Expr.binary _ _) _
termination_by remaining s

theorem After.operators (term : Terminal base.tokens) (read : Readers base)
    (flag) (m) (pos : 0 < m) (lhs seen) : After base (Vive.Surface.Parser.operators flag m lhs seen) :=
  fun _ before => run term read before flag m pos lhs seen

end ViveProofs.Parser.Total
