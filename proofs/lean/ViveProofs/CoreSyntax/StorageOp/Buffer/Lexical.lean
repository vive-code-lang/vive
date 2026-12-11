-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Signature
import ViveProofs.CoreSyntax.StorageOp.Buffer.Meaning

/-! A resolved buffer command supplies each role in the typed
    vocabulary when selected slots have physical place names. -/
namespace ViveProofs.CoreSyntax.StorageOp.Buffer

theorem lexical_on (s : NamesOn scope ws) : Meaning scope ws op → bufferOps.accepts ws := by
  rcases ws with _ | ⟨key,t⟩
  · exact False.elim
  operand_cases Meaning on key as h
  all_goals apply accepts_of_operands
  all_goals try simp only [Args.one,Args.two,Args.three,Args.four,Transfer,Pair,←exists_and_right,and_assoc] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals lexical_operands s

theorem lexical (s : Names scope) : Meaning scope ws op → bufferOps.accepts ws :=
  lexical_on (s.on _)

theorem form_on (names : NamesOn scope ws) (h : Meaning scope ws op) : Form ws :=
  ⟨bufferOps,by simp [sections,moreOps],lexical_on names h⟩

theorem form (names : Names scope) (h : Meaning scope ws op) : Form ws :=
  form_on (names.on _) h

end ViveProofs.CoreSyntax.StorageOp.Buffer
