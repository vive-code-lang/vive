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

theorem Body.checked (path lines i) (asm := false) : Result path (Frame.FamilyBody.read path lines i asm) := by
  have h := Body.result_iff.mp (Eq.refl (Frame.FamilyBody.read path lines i asm))
  generalize Frame.FamilyBody.read path lines i asm = out at *
  cases h with
  | ok => trivial
  | empty => exact Result.syntaxError _ _
  | uneven | unfinished => exact Result.syntaxError _ _

theorem Block.header_checked (path lines i) : Result path (Frame.StaticBlock.header path lines i) := by
  unfold Frame.StaticBlock.header
  refine (Result.lex ..).bind ?_
  intro ts _
  dsimp only
  split
  · exact Result.syntaxError (Site.atPosition (i+1) 1) "unterminated family rows"
  · trivial

theorem Block.checked (live : i < lines.size) : Result path (Frame.StaticBlock.read path lines i scope) := by
  unfold Frame.StaticBlock.read
  refine (Block.header_checked ..).bind ?_
  rintro ⟨ts,at_⟩ h
  have term := ((Block.capture_iff live).mp h).scan live |>.terminal
  exact (finished (ends scope) term).bind fun _ _ => (Body.checked ..).bind (by intros; trivial)

namespace Declared

private theorem head_end (kind asm) : Ends (Frame.DeclarationFamily.header kind asm) := by
  intro base term
  have params := formals_end (kind && !asm) kind term
  unfold Frame.DeclarationFamily.header Vive.Surface.Parser.memberName
  resolve params

private theorem definition_end (kind asm) : Ends (Frame.DeclarationFamily.definition kind asm) := by
  intro base term
  have head := head_end kind asm term
  have locals := locals_end term
  unfold Frame.DeclarationFamily.definition
  apply Total.After.bind _ _ head
  rintro ⟨nm,args⟩
  resolve locals

private theorem operands_end (params origin) : Ends (Frame.DeclarationFamily.operands params origin) := by
  intro base term
  have one (sep b f) : Total.After base (Frame.DeclarationFamily.actuals.next sep b f) := by
    have mark := valueSpan_end (b || f.key == "..") false term
    have syntactic := textual_end term
    unfold Frame.DeclarationFamily.actuals.next Frame.DeclarationFamily.operand Frame.DeclarationFamily.spelling
    resolve syntactic
  have loop (p sep n fs acc) : Total.After base (Frame.DeclarationFamily.actuals.go p sep n fs acc) := by
    induction fs generalizing sep n acc with
    | nil => exact Total.After.pure _
    | cons _ _ ih =>
      rw [Frame.DeclarationFamily.actuals.go]
      apply Total.After.bind _ _ Total.After.get
      intro s
      split
      · split <;> resolve Total.After.syntaxError
      · resolve ih
  have values (p sep n fs) : Total.After base (Frame.DeclarationFamily.actuals p sep n fs) :=
    loop p sep n fs []
  have spread (p fs omitted i) : Total.After base (Frame.DeclarationFamily.readRange origin p fs omitted i) := by
    unfold Frame.DeclarationFamily.readRange
    apply Total.After.bind _ _ (values p false _ _)
    intro args
    cases Frame.DeclarationFamily.fill origin args i omitted <;> resolve Total.After.syntaxError
  have args (p fs) : Total.After base (Frame.DeclarationFamily.arguments origin p fs) := by
    unfold Frame.DeclarationFamily.arguments
    apply Total.After.bind _ _ Total.After.get
    intro s
    dsimp only
    cases (Frame.DeclarationFamily.layout p s fs).1 <;> resolve spread
  unfold Frame.DeclarationFamily.operands
  resolve Total.After.expect

private theorem use_end (fs kind origin) : Ends (Frame.DeclarationFamily.call fs kind origin) := by
  intro base term
  have values (params) := operands_end params origin term
  unfold Frame.DeclarationFamily.call
  apply Total.After.bind _ _ Total.After.peek
  intro head
  apply Total.After.bind _ _ (Total.After.expect _)
  intro _
  apply Total.After.bind _ _ (Total.After.requireLexical _)
  intro _
  apply Total.After.bind _ _ (Total.After.reference term)
  intro name
  unfold Frame.DeclarationFamily.applyTemplate
  refine Total.After.bind _ _ Total.After.get ?_
  intro cursor
  dsimp only
  let t := Frame.DeclarationFamily.target origin name
  cases fs.at? cursor.path (Frame.TemplateScope.supplier? origin t.column) t.text with
  | none => exact Total.After.syntaxError _ _
  | some f =>
    dsimp only
    split
    · exact Total.After.syntaxError _ _
    simp only [pure_bind]
    apply Total.After.bind _ _ (values f.parameters)
    intro args
    dsimp only
    split <;> resolve values

private theorem checked (h : Ends p) : Result path (readLine p path text lineNum) := by
  unfold readLine
  refine (Result.lex ..).bind ?_
  intro ts read
  let s : Cursor := {path,tokens:=ts}
  have parsed := Result.finish (h (base:=s) (lex_terminal read).last).start
  refine parsed.bind ?_
  rintro ⟨v,last⟩ _
  dsimp only
  split
  · trivial
  · exact Result.syntaxError _ _

theorem signature_checked (kind path text n) : Result path (readLine (Frame.DeclarationFamily.header kind) path text n) :=
  checked (head_end kind false)

theorem definition_checked (kind assembly exported path text n) :
    Result path (readLine (Frame.DeclarationFamily.reader kind assembly exported) path text n) := by
  apply checked
  intro base term
  have decl := definition_end kind assembly term
  unfold Frame.DeclarationFamily.reader
  resolve decl

theorem application_checked (path text n fs kind) : Result path (Frame.DeclarationFamily.application path text n fs kind) :=
  checked (use_end fs kind none)

theorem invocation_checked (path r fs) : Result path (Frame.DeclarationFamily.invoke path r fs) :=
  checked (use_end fs true _)

end Declared

end ViveProofs.Parser.Family
