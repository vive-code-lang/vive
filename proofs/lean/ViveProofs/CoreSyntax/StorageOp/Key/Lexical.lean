-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Key.Meaning
import ViveProofs.CoreSyntax.StorageOp.Signature

/-! The structural reader produces a data or reference
    command with the complete lexical role list. -/
namespace ViveProofs.CoreSyntax.StorageOp.Key

private theorem owns (names : Named s n) (h : Value rs s n i) : Place n := names _ h.1

private theorem holds (names : Named s n) (h : Borrowed rs s k n i t) : Place n := names.typed h.1

theorem lexical_on (names : NamesOn scope ws) (fields : FieldsNamed rs) : Meaning rs scope ws op → Form ws := by
  rcases ws with _ | ⟨key,t⟩
  · exact WordOp.lexical_on names fields
  delta Meaning
  delta Meaning.match_1
  dsimp only
  repeat' (apply Cases.branch <;> intro c <;> try subst key)
  all_goals rcases t with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩
  all_goals try exact WordOp.lexical_on names fields
  all_goals intro h
  all_goals apply form_of_operands
  all_goals simp only [Related,Ordered,Args.one,Args.two] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals repeat' apply And.intro
  all_goals try rfl
  all_goals expose_names names
  all_goals solve_by_elim [Named.typed,owns,holds]

theorem lexical (names : Names scope) (fields : FieldsNamed rs) : Meaning rs scope ws op → Form ws :=
  lexical_on (names.on _) fields

end ViveProofs.CoreSyntax.StorageOp.Key
