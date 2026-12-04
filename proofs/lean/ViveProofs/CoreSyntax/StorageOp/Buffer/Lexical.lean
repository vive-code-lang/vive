-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Buffer.Resolution

/-! A resolved buffer command supplies each role in the typed
    vocabulary when selected slots have physical place names. -/
namespace ViveProofs.CoreSyntax.StorageOp.Buffer

theorem lexical_on (s : NamesOn scope ws) : Meaning scope ws op → bufferOps.accepts ws := by
  rcases ws with _ | ⟨key,t⟩
  · exact False.elim
  delta Meaning
  delta Meaning.match_1
  dsimp only
  repeat' (apply Cases.branch <;> intro c <;> try subst key)
  all_goals rcases t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩⟩
  all_goals try exact False.elim
  all_goals simp [Section.accepts,Section.families,bufferOps,family,Family.accepts,Family.verbs,
    Fits,Role.valid,Args.one,Args.two,Args.three,Args.four,Transfer,Pair,and_imp]
  all_goals intros
  all_goals expose_names s
  all_goals repeat' apply And.intro
  all_goals named_operand

theorem lexical (s : Names scope) : Meaning scope ws op → bufferOps.accepts ws :=
  lexical_on (s.on _)

theorem form_on (names : NamesOn scope ws) (h : Meaning scope ws op) : Form ws :=
  ⟨bufferOps,by simp [sections,moreOps],lexical_on names h⟩

theorem form (names : Names scope) (h : Meaning scope ws op) : Form ws :=
  form_on (names.on _) h

end ViveProofs.CoreSyntax.StorageOp.Buffer
