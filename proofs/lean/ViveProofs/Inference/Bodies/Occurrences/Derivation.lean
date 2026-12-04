-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Operands
import ViveProofs.Inference.Bodies.Blocks.Syntax

/-! A source block assigns an occurrence receipt to each
    command. The annotation includes mutable destinations,
    count indices and both lexical arms of a conditional. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

def Placed (reg : Registry) (ret : Ty) (xs : List Stmt) (ds : List Demand) :=
  ∃ p, Script reg ret xs p ∧ p.operands = operands ds

mutual
  theorem command (h : Blocks.Step c w st stop z ds) :
      z.procedures = w.procedures ∧ ∃ p, Command w.procedures c.result st p ∧ p.operands = operands ds := by
    cases h with
    | ret x =>
      obtain ⟨p,read,req⟩ := typed x
      exact ⟨rfl,_,.result read,by simp [req,save]⟩
    | binding x _ _ =>
      obtain ⟨_,read,req⟩ := typed x
      exact ⟨rfl,_,.bind read,by simp only [operand_append,needs,req]; simp [bindingTail,operands,Blocks.bindUse,label,save,demand]⟩
    | assignment _ _ x =>
      obtain ⟨_,read,req⟩ := typed x
      exact ⟨rfl,_,.assign read,by simp only [operand_append,assignment,needs,req]; simp [operands,Blocks.assignUse,label,save,demand]⟩
    | branch test l r =>
      obtain ⟨_,cond,n⟩ := typed test
      obtain ⟨_,_,yes,a⟩ := script l
      obtain ⟨_,_,no,b⟩ := script r
      exact ⟨rfl,_,.branch cond yes no,by simp [a,b,n]⟩
    | loop test body =>
      obtain ⟨_,c_,a⟩ := typed test
      obtain ⟨_,_,m,b⟩ := script body
      exact ⟨rfl,_,.loop c_ m,by simp [a,b]⟩
    | count end_ body =>
      obtain ⟨_,e,a⟩ := typed end_
      obtain ⟨_,_,loop,b⟩ := script body
      exact ⟨rfl,_,.count e loop,by simp only [operand_append,needs,a,b]; simp [operands,Blocks.countUse,countTail,label,save,demand]⟩
    | transfer _ => exact ⟨rfl,_,.transfer,rfl⟩

  theorem script (h : Blocks.Block c w xs stop z ds) : z.procedures = w.procedures ∧ Placed w.procedures c.result xs ds := by
    cases h with
    | empty => exact ⟨rfl,_,.nil,rfl⟩
    | done a =>
      obtain ⟨eq,_,s,n⟩ := command a
      exact ⟨eq,_,.cons s .nil,by simpa using n⟩
    | next a more =>
      obtain ⟨eq,_,s,n⟩ := command a
      obtain ⟨next,_,k,m⟩ := script more
      rw [eq] at k
      exact ⟨next.trans eq,_,.cons s k,by simp [n,m]⟩
end

end ViveProofs.Inference.Bodies.Occurrences
