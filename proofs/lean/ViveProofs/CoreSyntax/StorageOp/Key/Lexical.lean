-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Signature
import ViveProofs.CoreSyntax.StorageOp.Key.Meaning

/-! The structural reader produces a data or reference
    command with the complete lexical role list. -/
namespace ViveProofs.CoreSyntax.StorageOp.Key

theorem lexical_on (names : NamesOn scope ws) : Meaning rs scope ws op → Form ws := by
  form_cases Meaning in referenceOps, dataOps on ws as h
  all_goals simp only [Related,Ordered,Args.one,Args.two,Value,Borrowed,and_assoc] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals lexical_operands names

theorem lexical (names : Names scope) : Meaning rs scope ws op → Form ws :=
  lexical_on (names.on _)

end ViveProofs.CoreSyntax.StorageOp.Key
