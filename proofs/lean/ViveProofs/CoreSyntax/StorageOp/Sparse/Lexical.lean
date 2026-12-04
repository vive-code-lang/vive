-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Sparse.Meaning
import ViveProofs.CoreSyntax.StorageOp.Cases

/-! A resolved indexed-storage command supplies each role in the typed
    vocabulary when selected slots have physical place names. -/
namespace ViveProofs.CoreSyntax.StorageOp.Sparse

theorem lexical_on (s : NamesOn scope ws) (data : FieldsNamed rs) : Meaning rs scope ws op → slotOps.accepts ws := by
  rcases ws with _ | ⟨key,t⟩
  · exact False.elim
  delta Meaning
  delta Meaning.match_1
  dsimp only
  repeat' (apply Cases.branch <;> intro c <;> try subst key)
  all_goals rcases t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩⟩
  all_goals try exact False.elim
  all_goals simp [Section.accepts,Section.families,slotOps,family,Family.accepts,Family.verbs,
    Fits,Role.valid,Args.one,Args.two,Args.three,Args.four,Ticket,Item,Pair,and_imp]
  all_goals intros
  all_goals try {apply Exchange.roles_on (names := s) (data := data); assumption}
  all_goals expose_names s
  all_goals repeat' apply And.intro
  all_goals named_operand

theorem lexical (s : Names scope) (data : FieldsNamed rs) : Meaning rs scope ws op → slotOps.accepts ws :=
  lexical_on (s.on _) data

theorem form_on (names : NamesOn scope ws) (data : FieldsNamed rs) (h : Meaning rs scope ws op) : Form ws :=
  ⟨slotOps,by simp [sections,moreOps],lexical_on names data h⟩

theorem form (names : Names scope) (data : FieldsNamed rs) (h : Meaning rs scope ws op) : Form ws :=
  form_on (names.on _) data h

end ViveProofs.CoreSyntax.StorageOp.Sparse
