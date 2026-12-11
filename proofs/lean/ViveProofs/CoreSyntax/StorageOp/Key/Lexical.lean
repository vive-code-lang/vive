-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Cases
import ViveProofs.CoreSyntax.StorageOp.Key.Meaning
import ViveProofs.CoreSyntax.StorageOp.Signature

/-! The structural reader produces a data or reference
    command with the complete lexical role list. -/
namespace ViveProofs.CoreSyntax.StorageOp.Key

private theorem owns (names : Named s n) (h : Value rs s n i) : Place n := names _ h.1

private theorem holds (names : Named s n) (h : Borrowed rs s k n i t) : Place n := names.typed h.1

theorem lexical_on (names : NamesOn scope ws) : Meaning rs scope ws op → Form ws := by
  have domain : [referenceOps,dataOps] ⊆ sections := by simp [sections,moreOps]
  rcases ws with _ | ⟨key,t⟩
  · exact False.elim
  delta Meaning
  delta Meaning.match_1
  dsimp only
  repeat' (apply Cases.branch <;> intro c <;> try subst key)
  all_goals rcases t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩
  all_goals try exact False.elim
  all_goals intro h
  all_goals apply form_of_operands domain
  all_goals simp only [Related,Ordered,Args.one,Args.two] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals lexical_operands names
  all_goals first
    | (apply owns <;> assumption)
    | (apply holds <;> assumption)

theorem lexical (names : Names scope) : Meaning rs scope ws op → Form ws :=
  lexical_on (names.on _)

end ViveProofs.CoreSyntax.StorageOp.Key
