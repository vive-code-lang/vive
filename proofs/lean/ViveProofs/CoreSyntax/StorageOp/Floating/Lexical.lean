-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Signature
import ViveProofs.CoreSyntax.StorageOp.Floating.Meaning

/-! Checked floating instructions occupy their declared
    places in the physical operand grammar. -/
namespace ViveProofs.CoreSyntax.StorageOp.Floating

private theorem expression (s : NamesOn scope args) (dst : Place out) :
    Expression scope p i key args op → floatOps.accepts (key::out::args) := by
  operand_cases Expression on key as h
  all_goals apply accepts_of_operands
  all_goals refine ⟨dst,?_⟩
  all_goals try simp only [Args.one,Args.two,Args.three,Convert] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals first | exact ⟨numeric_word (s.get _) (show Integer .. from by assumption).1,rfl⟩ | lexical_operands s

theorem lexical_on (names : NamesOn s (key::out::args)) (h : Meaning s key out args op) : floatOps.accepts (key::out::args) := by
  unfold Meaning at h
  split at h
  · subst key
    obtain ⟨_,_,_,_,rfl,src,dst,_⟩ := h
    apply accepts_of_operands
    exact ⟨(names.get _).typed dst,(names.get _).typed src,rfl⟩
  · obtain ⟨_,_,dst,read⟩ := h
    exact expression names.tail.tail ((names.get _).typed dst) read

theorem lexical (names : Names s) (h : Meaning s key out args op) : floatOps.accepts (key::out::args) :=
  lexical_on (names.on _) h

end ViveProofs.CoreSyntax.StorageOp.Floating
