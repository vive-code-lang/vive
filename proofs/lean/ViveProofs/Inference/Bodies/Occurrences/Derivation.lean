-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Operands
import ViveProofs.Inference.Bodies.Blocks.Syntax

/-! A source block assigns an occurrence receipt to each
    command. The annotation includes mutable destinations,
    count indices and both lexical arms of a conditional. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

def Placed (reg : Catalog) (ret : Ty) (xs : List Stmt) (ds : List Demand) :=
  ∃ p, Script reg ret xs p ∧ p.operands = operands ds

mutual
  theorem command_with (h : Conversions.Scripts.Step dest c w st stop z hs ds) :
      z.procedures = w.procedures ∧ ∃ p, Command (withDomains dest w.procedures) c.result st p ∧ p.operands = operands ds := by
    cases h with
    | ret x =>
      obtain ⟨p,read,req⟩ := typed_with x
      exact ⟨rfl,_,.result read,by simp [req,save]⟩
    | binding x _ _ =>
      obtain ⟨_,read,req⟩ := typed_with x
      exact ⟨rfl,_,.bind read,by simp only [operand_append,needs,req]; simp [bindingTail,operands,Blocks.bindUse,label,save,demand]⟩
    | assignment _ _ x =>
      obtain ⟨_,read,req⟩ := typed_with x
      exact ⟨rfl,_,.assign read,by simp only [operand_append,assignment,needs,req]; simp [operands,Blocks.assignUse,label,save,demand]⟩
    | branch test l r =>
      obtain ⟨_,cond,n⟩ := typed_with test
      obtain ⟨_,_,yes,a⟩ := script_with l
      obtain ⟨_,_,no,b⟩ := script_with r
      exact ⟨rfl,_,.branch cond yes no,by simp [a,b,n]⟩
    | loop test body =>
      obtain ⟨_,c_,a⟩ := typed_with test
      obtain ⟨_,_,m,b⟩ := script_with body
      exact ⟨rfl,_,.loop c_ m,by simp [a,b]⟩
    | count end_ body =>
      obtain ⟨_,e,a⟩ := typed_with end_
      obtain ⟨_,_,loop,b⟩ := script_with body
      exact ⟨rfl,_,.count e loop,by simp only [operand_append,needs,a,b]; simp [operands,Blocks.countUse,countTail,label,save,demand]⟩
    | transfer _ => exact ⟨rfl,_,.transfer,rfl⟩

  theorem script_with (h : Conversions.Scripts.Block dest c w xs stop z hs ds) : z.procedures = w.procedures ∧ Placed (withDomains dest w.procedures) c.result xs ds := by
    cases h with
    | empty => exact ⟨rfl,_,.nil,rfl⟩
    | done a =>
      obtain ⟨eq,_,s,n⟩ := command_with a
      exact ⟨eq,_,.cons s .nil,by simpa using n⟩
    | next a more =>
      obtain ⟨eq,_,s,n⟩ := command_with a
      obtain ⟨next,_,k,m⟩ := script_with more
      rw [eq] at k
      exact ⟨next.trans eq,_,.cons s k,by simp [n,m]⟩
end

theorem command (h : Blocks.Step c w st stop z ds) :
    z.procedures = w.procedures ∧ ∃ p, Command w.procedures c.result st p ∧ p.operands = operands ds :=
  command_with (Conversions.DiscoveryRules.lift_step h)

theorem script (h : Blocks.Block c w xs stop z ds) : z.procedures = w.procedures ∧ Placed w.procedures c.result xs ds :=
  script_with (Conversions.DiscoveryRules.lift_block h)

end ViveProofs.Inference.Bodies.Occurrences
