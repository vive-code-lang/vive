-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Inputs
import ViveProofs.CoreSyntax.Refusal.Expansion

/-! Ordinary refusal expansion can change the last token while retaining the compared word. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Diagnostics.Sites
variable {s : Path o}

private theorem suffix (h : Ground w ws) : Ground w (ws.dropLast ++ ["else",lbl]) := by
  intro cmd
  have head : ws.headD "" ∈ heads := by
    cases ws
    · simp [heads] at cmd
    rename_i name rest
    cases rest
    · simp [heads] at cmd
    exact cmd
  specialize h head
  split at h
  · rename_i rest
    cases rest <;> exact h
  · rename_i rest
    cases rest
    · change CoreSyntax.Decode.operand "else" → _
      simp [CoreSyntax.Decode.operand]
    exact h
  · contradiction

private theorem refusals (h : Grounded d) : Grounded (expandRefusals d) := by
  have body : CommandsOf (Visible d) (expandRefusals d) := by
    intro line mem
    simp only [expandRefusals,Id.run,bind,pure,Id.instMonad] at mem
    split at mem <;> try exact h _ mem
    dsimp only at mem
    split at mem
    case' isFalse =>
      obtain mem|rfl := Array.mem_push.mp mem
      case inr => exact Ground.plain (by simp [Line.words,Vive.Source.Instruction.words,heads])
    all_goals
      obtain ⟨src,old,rfl⟩ := Array.mem_map.mp mem
      change Ground (Visible d) (CoreSyntax.Refusal.rewrite src).words
      by_cases req : CoreSyntax.Refusal.Request src
      · rw [CoreSyntax.Refusal.rewrite_asked req]
        exact suffix (h _ old)
      rw [CoreSyntax.Refusal.rewrite_same req]
      exact h _ old
  have signature : layout d = layout (expandRefusals d) := by
    unfold expandRefusals
    split <;> rfl
  exact fun l m => (body l m).mono (fun _ w => visible_iff.mpr (signature ▸ visible_iff.mp w))

theorem resolved (h : Grounded s.prepared.decl) : Grounded s.resolver.decl := by
  have fresh : Grounded (o.scope.apply s.prepared).decl := by
    intro line mem
    obtain ⟨pc,hit⟩ := Array.mem_iff_getElem?.mp mem
    rw [o.scope.lineAt] at hit
    obtain ⟨src,at_,rfl⟩ := Option.map_eq_some'.mp hit
    have old : Ground (Visible (o.scope.apply s.prepared).decl) src.words :=
      (h src (Array.mem_of_getElem? at_)).mono fun _ v => by
        have valid := visible_iff.mp v
        exact visible_iff.mpr valid
    split
    · unfold Admission.routedLine
      split <;> try exact old
      split <;> try exact old
      exact Ground.plain (by simp [Line.words,Vive.Source.Instruction.words,heads])
    · exact old
  have base := refusals fresh
  apply base.same (next:=s.resolver.decl) _ rfl
  simp only [layout,Path.resolver,Admission.resolution,List.map_map,Function.comp_def]
  rfl

private theorem names_eq (d : Proc) : (bindings d.slots).map Prod.fst = names d := by
  simp only [bindings,List.map_map,Function.comp_def,bindSlot,names]

theorem ready (ok : o.Produces src mode p) (hit : q ∈ p.procs) (power : o.Frame q s.candidate)
    (impl : Typing.body q) (h : Grounded s.prepared.decl) : Ready s := by
  have names_ := congrArg (List.map Prod.fst) (visible power impl)
  simp only [names_eq] at names_
  have unique : (names s.resolver.input).Nodup := names_.symm ▸ (ok.scopeNames hit).distinct
  intro line mem
  apply ((resolved h) _ mem).mono
  intro name established
  exact WordSlot.at_ established unique

end ViveProofs.Execution.Specialization
