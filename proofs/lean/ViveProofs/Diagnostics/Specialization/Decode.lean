-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Reification
import ViveProofs.Diagnostics.Sites.Path
import ViveProofs.Diagnostics.SourceRows.Elaborate
import ViveProofs.Text.Map

/-! Only direct control or a prepared invocation can occur at a fault-spelled row. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open CoreSyntax
open CoreSyntax.Decode (Control)

private theorem prefix_ (cut : CoreSyntax.Cut p words before after) : words.takeWhile p = before := by
  rw [cut.source,List.takeWhile_append_of_pos cut.items]
  cases after with
  | nil => simp
  | cons w tail => simp [cut.stop w tail rfl]

private theorem control (ctl : Control label words ins) (h : words.takeWhile Decode.operand = ["fault"]) :
    FaultOrCall ins := by
  cases ctl <;> first | exact .fault | simp [Decode.operand] at h

private theorem invalid (p : Program) (s : Check.OperandScope) : (Check.resolveOp p s ["fault"]).isOk = false := by
  have no : "fault".contains '.' = false := by
    rw [Text.contains_false_iff]
    decide
  have outside : Vive.Source.StorageOp.group? "fault" = none := rfl
  simp [Check.resolveOp,Check.resolveOrdinaryOp,no,outside]
  rfl

private theorem primitive (legal : Decode.Primitive p s words op types table) : words ≠ ["fault"] := by
  intro key
  subst words
  cases table with
  | none =>
    have bad := invalid p s
    change Check.resolveOp p s ["fault"] = .ok op at legal
    rw [legal] at bad
    contradiction
  | some _ =>
    obtain ⟨_,_,bad,_⟩ := legal
    simp at bad

theorem decoded {o : Admission.Origin} (s : Sites.Path o) {i : Nat}
    (at_ : s.code[i]? = some ins) (here : s.resolver.decl.body[i]? = some line)
    (words : raw line = ["fault"]) : FaultOrCall ins := by
  obtain ⟨_,lookup,done⟩ := (Resolution.code_result _ s.resolved).2 i ins at_
  cases Option.some.inj (lookup.symm.trans here)
  have form := ((Decode.instruction_iff _).mp done).1
  change Decode.Resolution _ _ _ _ _ _ ((o.scope.apply s.prepared).callAt i) _ at form
  rw [Admission.CallScope.callAt] at form
  cases call : s.prepared.callAt i with
  | none =>
    rw [call] at form
    rcases form with direct | ⟨_,_,_,_,cut,source,_⟩
    · exact control direct words
    · exact (primitive source ((prefix_ cut).symm.trans words)).elim
  | some payload =>
    obtain ⟨op,edges⟩ := payload
    rw [call] at form
    obtain ⟨_,_,_,rfl⟩ := form
    exact .call (SourceRows.invocation s.prepare call)

end ViveProofs.Diagnostics.Specialization
