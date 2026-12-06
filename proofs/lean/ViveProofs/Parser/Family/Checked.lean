-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Bindings
import ViveProofs.Parser.Family.Block.Read
import ViveProofs.Parser.Family.Outcomes
import ViveProofs.Parser.Total.Result

/-! Every family header, template region, and direct application
    either satisfies its complete source judgment or yields a
    located diagnostic on the given input path. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Total (Result)
open Frame.DeclarationFamily (readLine)
open scoped Total Pass.Recursion

private theorem finished (h : Ends p) (term : Terminal ts) :
    Result path (Pass.finish (p <* expect "<eof>") {path,tokens:=ts}) := by
  let s : Cursor := {path,tokens:=ts}
  have body := h (base:=s) term.last
  have full : Total.After s (p <* expect "<eof>") := by
    change Total.After s (p >>= fun x => expect "<eof>" >>= fun _ => pure x)
    resolve Total.After.expect
  exact Result.finish full.start

theorem Body.checked (path lines i) : Result path (Frame.FamilyBody.read path lines i) := by
  have h := Body.result_iff.mp (Eq.refl (Frame.FamilyBody.read path lines i))
  generalize Frame.FamilyBody.read path lines i = out at *
  cases h with
  | ok => trivial
  | empty => exact Result.syntaxError _ _
  | uneven => exact Result.syntaxError _ _

private theorem capture (path lines i) : Result path (Frame.StaticBlock.header path lines i) := by
  unfold Frame.StaticBlock.header
  refine (Result.lexFrame ..).bind ?_
  intro ts _
  dsimp only
  split
  · split
    · exact Result.syntaxError (Site.atPosition (i+1) 1) "unterminated family rows"
    · exact (Result.lexFrame ..).bind (by intros; trivial)
  · trivial

theorem Block.checked (live : i < lines.size) : Result path (Frame.StaticBlock.read path lines i) := by
  unfold Frame.StaticBlock.read
  refine (capture ..).bind ?_
  rintro ⟨ts,at_⟩ h
  have term := ((Block.capture_iff live).mp h).scan live |>.terminal
  exact (finished (ends none) term).bind fun _ _ => (Body.checked ..).bind (by intros; trivial)

namespace Declared

private theorem head_end (kind) : Ends (Frame.DeclarationFamily.header kind) := by
  intro base term
  have params := parameters_end true false false term
  have plain := plainParameters_end term
  unfold Frame.DeclarationFamily.header Frame.DeclarationFamily.formals
  resolve params

private theorem definition_end (kind) : Ends (Frame.DeclarationFamily.definition kind) := by
  intro base term
  have head := head_end kind term
  have item : Ends Frame.DeclarationFamily.localName := by
    intro base _
    unfold Frame.DeclarationFamily.localName
    resolve Total.After.expect
  have locals := comma_end item term
  unfold Frame.DeclarationFamily.definition
  apply Total.After.bind _ _ head
  rintro ⟨nm,args⟩
  resolve locals

private theorem marked_end (row paren) : Ends (Frame.DeclarationFamily.markedArgument row paren) := by
  intro base term
  have item := argument_end paren term
  unfold Frame.DeclarationFamily.markedArgument
  resolve item

private theorem actuals_end (params origin paren) : Ends (Frame.DeclarationFamily.actuals params origin paren) := by
  intro base term
  cases origin with
  | none =>
    have plain := separated_end (argument_end paren) params.size #[] paren term
    unfold Frame.DeclarationFamily.actuals
    resolve plain
  | some row =>
    have marked := separated_end (marked_end row paren) params.size #[] paren term
    unfold Frame.DeclarationFamily.actuals
    resolve marked

private theorem operands_end (params origin) : Ends (Frame.DeclarationFamily.operands params origin) := by
  intro base term
  have values (paren) := actuals_end params origin paren term
  unfold Frame.DeclarationFamily.operands
  resolve Total.After.expect

private theorem use_end (fs kind origin) : Ends (Frame.DeclarationFamily.call fs kind origin) := by
  intro base term
  have values (params) := operands_end params origin term
  unfold Frame.DeclarationFamily.call
  apply Total.After.bind _ _ (Total.After.expect _)
  intro _
  apply Total.After.bind _ _ Total.After.identifier
  intro name
  cases fs[name.text]? <;> resolve values

private theorem checked (h : Ends p) : Result path (readLine p path text lineNum) := by
  unfold readLine
  refine (Result.lexFrame ..).bind ?_
  intro ts read
  let s : Cursor := {path,tokens:=ts}
  have parsed := Result.finish (h (base:=s) (mixed_terminal read).last).start
  refine parsed.bind ?_
  rintro ⟨v,last⟩ _
  dsimp only
  split
  · trivial
  · exact Result.syntaxError _ _

theorem signature_checked (kind path text n) : Result path (readLine (Frame.DeclarationFamily.header kind) path text n) :=
  checked (head_end kind)

theorem definition_checked (kind path text n) : Result path (readLine (Frame.DeclarationFamily.definition kind) path text n) :=
  checked (definition_end kind)

theorem application_checked (path text n fs kind) : Result path (Frame.DeclarationFamily.application path text n fs kind) :=
  checked (use_end fs kind none)

theorem invocation_checked (path r fs) : Result path (Frame.DeclarationFamily.invoke path r fs) :=
  checked (use_end fs true _)

end Declared

end ViveProofs.Parser.Family
