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

private theorem colon : w.endsWith ":" ↔ Label w := Text.endsWith_iff w ":"

theorem Position.statement (p : Position ws labels cmd args) :
    (Vive.Source.statement ws).2 = cmd :: args := by
  cases p <;> simp_all [Vive.Source.statement,colon]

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

theorem call_line (cmd : Direct op) (words : (statement (ln : Line).words).2 = op :: target :: args)
    (ok : ByteFields.resolveLine ls receiver ln = .ok out) :
    ∃ xs, CallInputs ls receiver (target :: args) (target :: xs) ∧
      (statement out.words).2 = op :: target :: xs ∧ out.location = ln.location := by
  have resolved := resolve_iff.mp ok
  have loc := congrArg Line.location resolved.metadata
  cases resolved with
  | empty eq => rw [eq] at words; cases words
  | mark eq label =>
    simp [eq,statement,colon,label] at words
  | operation site edited =>
    rename_i edit
    obtain ⟨rfl,rfl⟩ := List.cons.inj (words.symm.trans site.statement)
    have terms := inputs cmd (operands_iff.mpr edited)
    obtain ⟨xs,each,eq⟩ := terms
    have source := (site.edited edit).statement
    rw [←eq] at source
    exact ⟨_,⟨xs,each,rfl⟩,source,loc⟩

end ViveProofs.CoreSyntax.Physical.Bytes
