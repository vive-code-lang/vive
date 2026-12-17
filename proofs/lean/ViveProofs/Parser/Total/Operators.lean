-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total.Atoms

/-! A nonempty infix tail consumes its operator before reading
    the right operand. At a positive floor the terminal marker
    ends the tail. -/
namespace ViveProofs.Parser.Total
open Vive.Surface
open Vive.Surface.Parser (operators power membership)
open scoped Pass.Recursion

private def isMember (s : Cursor) := (token s).text == "in"

private def rank (s : Cursor) :=
  if isMember s then 4 else power (token s).text

private theorem zero (s : Cursor) (eof : (token s).text = "<eof>") : rank s = 0 := by
  simp [rank,isMember,eof]
  decide

private theorem run (term : Terminal base.tokens) (read : Readers base) (before : Span base s)
    (m) (pos : 0 < m) (lhs seen) : Preserves (operators m lhs seen) s := by
  rw [operators]
  apply After.peek.start.bind
  intro op u hit
  obtain ⟨rfl,rfl⟩ := reads_peek.mp hit
  by_cases low : rank s < m
  · unfold rank isMember at low
    simp only [low,↓reduceIte]
    exact (After.pure lhs).start
  have live : (token s).text ≠ "<eof>" := fun eof => low (by rw [zero s eof]; exact pos)
  have high := low
  unfold rank isMember at high
  simp only [high,↓reduceIte,pure_bind]
  change Preserves (if ((token s).text == "-" && ((token s).part matches .assembled ..)) then _ else _) s
  by_cases joined : ((token s).text == "-" && ((token s).part matches .assembled ..)) = true
  · rw [if_pos joined]
    exact (After.syntaxError _ _).start
  rw [if_neg joined]
  let power := rank s
  by_cases repeated : (power == 4 && seen) = true
  · unfold rank isMember at low
    unfold power rank isMember at repeated
    simp only [low,repeated,↓reduceIte,pure_bind]
    exact (After.syntaxError _ _).start
  unfold rank isMember at low
  unfold power rank isMember at repeated
  simp only [low,repeated,Bool.false_eq_true,↓reduceIte,pure_bind]
  apply (After.discard _ After.take).start.bind
  intro _ u move
  have from_ := (Consumes.discard _ Consumes.take) _ _ _ move
  have inner := before.trans (Span.advance.trans from_)
  have go (q : Parse Expr) (right : Preserves q u) (put : Expr → Expr) (marks) :
      Preserves (q >>= fun x => operators m (put x) marks) u := by
    apply right.bind
    intro next v value
    have span := right.span value
    have smaller := (term.next before).smaller live (from_.trans span)
    exact run term read (inner.trans span) m pos (put next) marks
  by_cases mem : ((token s).text == "in") = true
  all_goals simp only [mem,Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind]
  · exact go _ (After.membership term read _ _ u inner) id _
  · exact go _ (read.value _ (Nat.zero_lt_succ _) u inner) (Expr.binary _ _) _
termination_by remaining s

theorem After.operators (term : Terminal base.tokens) (read : Readers base)
    (m) (pos : 0 < m) (lhs seen) : After base (Vive.Surface.Parser.operators m lhs seen) :=
  fun _ before => run term read before m pos lhs seen

end ViveProofs.Parser.Total
