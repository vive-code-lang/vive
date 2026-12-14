-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Calls
import ViveProofs.CoreSyntax.Physical.Bytes.Resolve

/-! A direct call keeps its target and its optional label before
    and after the byte-layout pass. The only substitutions among
    its operands are the per-position extent resolutions. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Source (statement)
open Vive.Core (Line ByteFields)
open Call (Direct)

private theorem Position.substitute (p : Position ws labels cmd args) (xs : List String) :
    Position (labels ++ cmd :: xs) labels cmd xs := by
  cases p with
  | direct h => exact .direct h
  | labeled h => exact .labeled h

private theorem Position.edited (p : Position (ln : Line).words labels cmd args) (edit : Option (List String)) :
    Position (applyEdit ln labels cmd edit).words labels cmd (edit.getD args) := by
  cases edit with
  | none => exact p
  | some xs => exact p.substitute xs

private theorem ordinary (cmd : Direct op) (words : (statement (ln : Line).words).2 = op :: target :: args)
    (resolved : Regular ls receiver ln out) :
    ∃ xs, CallInputs ls receiver (target :: args) (target :: xs) ∧
      (statement out.words).2 = op :: target :: xs ∧ out.location = ln.location := by
  have loc := congrArg Line.location resolved.metadata
  cases resolved with
  | empty eq => rw [eq] at words; cases words
  | mark eq label =>
    have marked := (Text.endsWith_iff _ ":").mpr label
    simp [eq,statement,marked] at words
  | operation site edited =>
    rename_i edit
    obtain ⟨rfl,rfl⟩ := List.cons.inj (words.symm.trans site.statement)
    have terms := inputs cmd (operands_iff.mpr edited)
    obtain ⟨xs,each,eq⟩ := terms
    have source := (site.edited edit).statement
    rw [←eq] at source
    exact ⟨_,⟨xs,each,rfl⟩,source,loc⟩

def unmarked (args : List String) := args.takeWhile (fun w => !["->","else","?"].contains w)

def InputsAt (ls : List ByteFields) (recv : String → Bool) (i : Vive.Source.Instruction)
    (target : String) (args words : List String) :=
  match i with
  | .supplied c => ∃ xs, Types.Each (Extent ls recv) c.args xs ∧ words = Vive.Source.Call.given xs
  | _ => ∃ xs, CallInputs ls recv (target :: args) (target :: xs) ∧ words = unmarked xs

private theorem Regular.before (r : Regular ls recv ln out) (h : ln.content.before ws = unmarked ws) :
    out.content.before ws = unmarked ws := by
  cases r with
  | empty | mark => exact h
  | @operation labels cmd args edit site form => cases edit <;> first | exact h | rfl

theorem call_line (cmd : Direct op) (words : (statement (ln : Line).words).2 = op :: target :: args)
    (ok : ByteFields.resolveLine ls recv ln = .ok out) :
    ∃ xs, InputsAt ls recv ln.content target args (out.content.before xs) ∧
      (statement out.words).2 = op :: target :: xs ∧ out.location = ln.location := by
  have info := resolve_iff.mp ok
  cases form : ln.content with
  | supplied c =>
    simp only [Resolve,form] at info
    obtain ⟨xs,each,rfl⟩ := info
    simp only [Line.words,form,Vive.Source.Instruction.words,Call.Supplied.statement,Call.Supplied.body] at words ⊢
    cases words
    exact ⟨_,⟨_,each,rfl⟩,rfl,True.intro⟩
  | text _ | invoke _ =>
    simp only [Resolve,form] at info
    obtain ⟨xs,old,shape,where_⟩ := ordinary cmd words info
    exact ⟨xs,⟨xs,old,info.before (by rw [form]; rfl)⟩,shape,where_⟩

end ViveProofs.CoreSyntax.Physical.Bytes
