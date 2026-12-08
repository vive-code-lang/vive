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

theorem Block.checked (live : i < lines.size) : Result path (Frame.StaticBlock.read path lines i scope) := by
  unfold Frame.StaticBlock.read
  refine (capture ..).bind ?_
  rintro ⟨ts,at_⟩ h
  have term := ((Block.capture_iff live).mp h).scan live |>.terminal
  exact (finished (ends scope) term).bind fun _ _ => (Body.checked ..).bind (by intros; trivial)

namespace Declared

private theorem head_end (kind) : Ends (Frame.DeclarationFamily.header kind) := by
  intro base term
  have params := formals_end kind term
  unfold Frame.DeclarationFamily.header
  resolve params

private theorem definition_end (kind) : Ends (Frame.DeclarationFamily.definition kind) := by
  intro base term
  have head := head_end kind term
  have locals := locals_end term
  unfold Frame.DeclarationFamily.definition
  apply Total.After.bind _ _ head
  rintro ⟨nm,args⟩
  resolve locals

private theorem operands_end (params origin policy) : Ends (Frame.DeclarationFamily.operands params origin policy) := by
  intro base term
  have one (b f) : Total.After base (Frame.DeclarationFamily.operand f b) := by
    have mark := valueSpan_end (b || f.key == "..") term
    have syntactic := textual_end (b || f.key == "..") term
    unfold Frame.DeclarationFamily.operand Frame.DeclarationFamily.spelling
    resolve syntactic
  have values (p sep fs) : Total.After base (Frame.DeclarationFamily.actuals p sep fs) := by
    induction fs generalizing sep with
    | nil => exact Total.After.pure _
    | cons _ _ ih => rw [Frame.DeclarationFamily.actuals]; resolve ih
  have direct (p fs) : Total.After base (Frame.DeclarationFamily.positional p policy fs) := by
    unfold Frame.DeclarationFamily.positional
    simp only [pure_bind,bind_pure]
    split
    · apply Total.After.bind _ _ Total.After.get
      intro s
      split
      · exact values _ _ _
      · apply Total.After.bind _ _ (values p false _)
        intro xs
        apply Total.After.bind _ _ Total.After.get
        intro t
        split <;> resolve Total.After.syntaxError
    · exact values _ _ _
  have spread (p fs omitted i) : Total.After base (Frame.DeclarationFamily.readRange origin p fs omitted i) := by
    unfold Frame.DeclarationFamily.readRange
    apply Total.After.bind _ _ (values p false _)
    intro args
    cases Frame.DeclarationFamily.fill origin args i omitted <;> resolve Total.After.syntaxError
  have args (p fs) : Total.After base (Frame.DeclarationFamily.arguments origin p fs policy) := by
    unfold Frame.DeclarationFamily.arguments
    apply Total.After.bind _ _ Total.After.get
    intro s
    cases Frame.DeclarationFamily.layout p s fs policy <;> resolve spread
  unfold Frame.DeclarationFamily.operands
  resolve Total.After.expect

private theorem use_end (fs kind origin) : Ends (Frame.DeclarationFamily.call fs kind origin) := by
  intro base term
  have values (params policy) := operands_end params origin policy term
  have front : Total.After base (Frame.DeclarationFamily.callHead kind) := by
    unfold Frame.DeclarationFamily.callHead
    resolve Total.After.expect
  have mode : Total.After base Frame.Logical.arithmeticPolicy := by
    unfold Frame.Logical.arithmeticPolicy
    apply Total.After.bind _ _ Total.After.take
    intro t
    apply Total.After.bind _ _ (Total.After.accept _)
    intro a
    cases Vive.Source.ArithmeticMode.read? t.text a <;> resolve Total.After.syntaxError
  have suffix (policy family args) : Total.After base (Frame.DeclarationFamily.callMode policy family args) := by
    unfold Frame.DeclarationFamily.callMode
    cases family.declaredMode? args <;> resolve mode
  unfold Frame.DeclarationFamily.call
  apply Total.After.bind _ _ front
  intro _
  apply Total.After.bind _ _ Total.After.identifier
  intro name
  cases fs.lookup? name.text <;> resolve values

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

theorem definition_checked (kind assembly path text n) : Result path (readLine (reader kind assembly) path text n) := by
  apply checked
  intro base term
  have decl := definition_end kind term
  cases assembly
  · exact decl
  · change Total.After base (expect "asm" >>= fun _ => Frame.DeclarationFamily.definition kind)
    resolve decl

theorem application_checked (path text n fs kind) : Result path (Frame.DeclarationFamily.application path text n fs kind) :=
  checked (use_end fs kind none)

theorem invocation_checked (path r fs) : Result path (Frame.DeclarationFamily.invoke path r fs) :=
  checked (use_end fs true _)

end Declared

end ViveProofs.Parser.Family
