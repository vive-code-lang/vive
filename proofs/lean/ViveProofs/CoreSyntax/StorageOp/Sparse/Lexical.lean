-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Signature
import ViveProofs.CoreSyntax.StorageOp.Sparse.Meaning

/-! A resolved indexed-storage command supplies each role in the typed
    vocabulary when selected slots have physical place names. -/
namespace ViveProofs.CoreSyntax.StorageOp.Sparse

theorem lexical_on (s : NamesOn scope ws) (data : FieldsNamed rs) : Meaning rs scope ws op → slotOps.accepts ws := by
  rcases ws with _ | ⟨key,t⟩
  · exact False.elim
  operand_cases Meaning on key as h
  all_goals apply accepts_of_operands
  all_goals try { obtain ⟨a,b,c,d⟩ := Exchange.roles_on h s data; exact ⟨a,b,c,d,rfl⟩ }
  all_goals try simp only [Args.one,Args.two,Args.three,Args.four,Ticket,Item,Pair,←exists_and_right,and_assoc] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals lexical_operands s

theorem lexical (s : Names scope) (data : FieldsNamed rs) : Meaning rs scope ws op → slotOps.accepts ws :=
  lexical_on (s.on _) data

theorem form_on (names : NamesOn scope ws) (data : FieldsNamed rs) (h : Meaning rs scope ws op) : Form ws :=
  ⟨slotOps,by simp [sections,moreOps],lexical_on names data h⟩

theorem form (names : Names scope) (data : FieldsNamed rs) (h : Meaning rs scope ws op) : Form ws :=
  form_on (names.on _) data h

end ViveProofs.CoreSyntax.StorageOp.Sparse
