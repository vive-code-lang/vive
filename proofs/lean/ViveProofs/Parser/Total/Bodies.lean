-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total.Loops
import ViveProofs.Parser.Pattern

/-! Defined reads of blocks, match arms and statements assuming
    defined recursive reads after their leading token. -/
namespace ViveProofs.Parser.Total
open Vive.Surface
open scoped Pass.Recursion

structure Readers (base : Cursor) : Prop where
  value : ∀ m, 0 < m → After base (expression m)
  stmt : After base statement
  body : After base block

theorem Shortens.closed (opening) (q : Bool → Parse (ForInStep β))
    (item : Consumes (q false)) (end_ : Advances (q true)) :
    Shortens (Vive.Surface.Parser.closeBlock opening >>= q) := by
  intro s x t term run
  obtain ⟨b,_,read,step⟩ := (reads_bind ..).mp run
  cases b with
  | false =>
    obtain ⟨inside,rfl⟩ := continues.mp read
    have live : (token s).text ≠ "<eof>" := by intro e; simp [InBlock,e] at inside
    exact term.smaller live (item _ _ _ step)
  | true =>
    obtain ⟨brace,rfl⟩ := closes.mp read
    exact term.smaller (by simp [brace]) (end_ _ _ _ step)

theorem After.braces_lead {read : Parse α} (term : Terminal base.tokens) (eat : Consumes read)
    (body : After (Parser.advance base) read) : After base (Vive.Surface.Parser.braces read) := by
  have inside : Terminal (Parser.advance base).tokens := term
  unfold Vive.Surface.Parser.braces
  apply After.bind _ _ After.peek
  intro opening
  apply After.consumed _ _ (After.expect "{") (Consumes.expect "{")
  intro _
  resolve Shortens.closed, Consumes.first

theorem After.braces {read : Parse α} (term : Terminal base.tokens) (eat : Consumes read)
    (body : After base read) : After base (Vive.Surface.Parser.braces read) :=
  braces_lead term eat body.advance

theorem After.arms {read : Token → Array Token → Token → Parse α} (term : Terminal base.tokens)
    (move : ∀ tag payload arrow, Advances (read tag payload arrow))
    (body : ∀ tag payload arrow, After base (read tag payload arrow)) :
    After base (Vive.Surface.Parser.matchArms read) := by
  unfold Vive.Surface.Parser.matchArms
  resolve After.braces, Consumes.first, After.payloads

theorem After.block (term : Terminal base.tokens) (reads : Readers (Parser.advance base)) :
    After base Vive.Surface.block := by
  rw [Vive.Surface.block]
  exact braces_lead term consumes_statement reads.stmt

theorem After.branchBody (reads : Readers base) : After base Vive.Surface.branchBody := by
  rw [Vive.Surface.branchBody.eq_def]
  apply After.bind _ _ After.peek
  intro t
  split <;> resolve reads.body, reads.stmt

theorem leading (q : Unit → Parse α) (next_ : ∀ x, After (advance base) (q x)) :
    After base (discard take >>= q) :=
  After.consumed _ _ (After.discard _ After.take) (Consumes.discard _ Consumes.take) next_

theorem namedStart (q : Token → Parse α) (next_ : ∀ x, After (advance base) (q x)) :
    After base (identifier >>= q) :=
  After.consumed _ _ After.identifier Consumes.identifier next_

theorem After.statementFrom (term : Terminal base.tokens) (reads : Readers (Parser.advance base)) (tok : Token) :
    After base (Vive.Surface.statementFrom tok) := by
  have inside : Terminal (Parser.advance base).tokens := term
  have e := reads.value 1 (by decide)
  have b := reads.body
  have child := reads.stmt
  have branch := After.branchBody reads
  rw [Vive.Surface.statementFrom.eq_def]
  simp only [Vive.Surface.Parser.replacement, Vive.Surface.Parser.assignmentOp,
    Vive.Surface.Parser.returned,Vive.Surface.Parser.locatedStatement]
  split
  all_goals try (apply leading; intro _)
  all_goals resolve namedStart, After.arms, After.typeRef, After.payloads, forward.branchBody

theorem After.statement (term : Terminal base.tokens) (reads : Readers (Parser.advance base)) :
    After base Vive.Surface.statement := by
  rw [Vive.Surface.statement]
  simp only [Vive.Surface.Parser.locatedStatement]
  resolve After.statementFrom

end ViveProofs.Parser.Total
