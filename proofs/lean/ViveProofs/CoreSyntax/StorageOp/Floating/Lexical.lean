-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Floating.Meaning
import ViveProofs.CoreSyntax.StorageOp.Cases

/-! Checked floating instructions occupy their declared
    places in the physical operand grammar. -/
namespace ViveProofs.CoreSyntax.StorageOp.Floating

private theorem expression (s : Names scope) (dst : Place out) :
    Expression scope p i key args op → floatOps.accepts (key::out::args) := by
  delta Expression
  delta Expression.match_1
  dsimp only
  repeat' (apply Cases.branch <;> intro c <;> try subst key)
  all_goals rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩
  all_goals try exact False.elim
  all_goals simp [Section.accepts,Section.families,floatOps,family,Family.accepts,Family.verbs,
    Fits,Role.valid,Args.one,Args.two,Args.three,Convert,and_imp,dst]
  all_goals intros
  all_goals repeat' apply And.intro
  all_goals solve_by_elim [s.typed,s.word]

theorem lexical (names : Names s) (h : Meaning s key out args op) : floatOps.accepts (key::out::args) := by
  unfold Meaning at h
  split at h
  · subst key
    obtain ⟨_,_,_,_,rfl,src,dst,_⟩ := h
    refine ⟨_,.tail _ (.head _),.head _,?_⟩
    exact ⟨names.typed dst,names.typed src,rfl⟩
  · obtain ⟨_,_,dst,read⟩ := h
    exact expression names (names.typed dst) read

end ViveProofs.CoreSyntax.StorageOp.Floating
