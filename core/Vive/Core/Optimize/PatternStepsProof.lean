-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison.Proof
import Vive.Core.Optimize.PatternSteps
import Vive.Core.Reference.Primitive.Execution

namespace Vive.Core.CheckedProc
open Reference

/-- The original comparison selects this destination without changing the frame or memory. -/
theorem zeroBranch_step (p : CheckedProc)
    (test : p.zeroBranch? pc = some (i,z,n)) (read : readArg s (.reg i) = .ok x) :
    ∃ f a b yes no ok, p.code[pc]? = some (.step (.cmp f a b) yes no) ∧
      runOp policy s m (.cmp f a b) = .ok ⟨ok,s,m⟩ ∧
      (if ok then yes else no) = (if x == 0 then z else n) := by
  have lit (k : UInt64) : readArg s (.lit k) = .ok k := rfl
  simp only [zeroBranch?] at test
  split at test <;> try contradiction
  all_goals
    obtain ⟨zero,eq,edges⟩ := Option.map_eq_some'.mp test
    obtain ⟨rfl,paths⟩ := Prod.mk.inj edges
    have value := IR.Cmp.zeroEdge_eval eq x
    simp only [Bool.false_eq_true,↓reduceIte] at value
    refine ⟨_,_,_,_,_,if x == 0 then zero else !zero,by assumption,?_,?_⟩
    · simp only [runOp,read,lit,value,bind,pure,Except.bind,Except.pure]
    · cases zero <;> cases paths <;> split <;> simp_all

end Vive.Core.CheckedProc
