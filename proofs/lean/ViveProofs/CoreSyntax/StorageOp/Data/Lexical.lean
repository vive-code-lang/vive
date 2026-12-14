-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Signature
import ViveProofs.CoreSyntax.StorageOp.Data.Meaning

/-! All payload and host member names originate in declarations.
    Variadic transfer operands correspond to assigned slots. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data

private theorem transfer (names : NamesOn s (k::n::ws)) (h : Transfer rs s mode n ws op) : Place n ∧ ∀ w ∈ ws, Place w := by
  obtain ⟨_,_,base,⟨_,_,assigned,_⟩,_⟩ := h
  exact ⟨(names.get n).place base,assigned.lexical_on names.tail.tail⟩

private theorem variant (names : NamesOn s (k::n::arm::ws)) (env : NominalNames rs) (h : Variant rs s mode n (Vive.SourceSlots.operandLabel arm) ws op) :
    Place n ∧ OperandName arm ∧ ∀ w ∈ ws, Place w := by
  obtain ⟨_,_,_,_,_,base,⟨_,_,r,_,hit,_,tag,_⟩,assigned,_⟩ := h
  have declared := label (env.cases r hit.member) tag
  refine ⟨(names.get n).place base,?_,assigned.lexical_on names.tail.tail.tail⟩
  cases quoted : Vive.SourceSlots.operandLabel? arm with
  | some _ => exact .inr ((Grammar.Lexical.quotedOperand_iff arm).mp (by simp [quoted]))
  | none => exact .inl (by simpa [Vive.SourceSlots.operandLabel,quoted] using declared)

private theorem host (names : NamesOn s ["field",dst,src,path]) (env : NominalNames rs)
    (h : Args.one Vive.Core.Operation.host (HostField rs s dst src path) op) :
    Operands [dataOps] "field" [dst,src,path] := by
  obtain ⟨_,member,_⟩ := h
  obtain ⟨out,base,field⟩ := member.lexical_on names env
  exact ⟨out,base,field,rfl⟩

theorem lexical_on (names : NamesOn s ws) (env : NominalNames rs) : Meaning rs s ws op → Form ws := by
  form_cases Meaning in dataOps on ws as h
  all_goals first | exact transfer names h | exact variant names env h | exact host names env h | skip
  all_goals simp only [Args.one,Args.two,Args.three,Duplicate,Drop,SystemOp.Meaning] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals lexical_operands names
  assumption

theorem lexical (names : Names s) (env : NominalNames rs) : Meaning rs s ws op → Form ws :=
  lexical_on (names.on _) env

end ViveProofs.CoreSyntax.StorageOp.Data
