-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Creation

/-! A live position and all of its declared parents survive each
    permitted transfer together. A constructor takes its parents
    from its operands, and a call obtains them from its signature. -/
namespace Vive.Core.Typing

variable {g : Env} {op : Op} {f : Frame}

theorem Positioned.advance (old : Positioned g f) (scope_ : PositionScope g) (header : CalleeSignature g op) (homes : DescriptorHomes g)
    (types : HasOperands g op) (reads : PositionUse g f op) (open_ : OpenFields g op) (copy : NoScopedCopies g op) :
    Positioned g (Typing.result g f op ok) := by
  intro i src owns root occupied_
  have state := old.active.advanceAt scope_.signature scope_.nominals header types.1 _ _ owns root occupied_
  refine ⟨state,fun j parent => ?_⟩
  have kind := (scope_.signature.parent scope_.layout (roots_bound root) owns root parent).2
  have initial : Needed f op j := by
    rcases result_at g f op ok i with same | ⟨v,here,action⟩
    · have before := same.symm.trans state
      have active := (old i src owns root ⟨_,before,rfl⟩).2 j parent
      exact ⟨active,protected_take (homes i src owns root j parent) types reads kind before parent⟩
    cases Option.some.inj (here.symm.trans state)
    exact action.parents scope_ header old types reads open_ copy owns root rfl parent
  exact scope_.keeps header types reads kind state parent initial.1 initial.2

theorem Positioned.result (old : Positioned g f) (scope_ : PositionScope g) (header : CalleeSignature g op) (homes : DescriptorHomes g)
    (types : HasOperands g op) (reads : Reads g f op) (open_ : OpenFields g op) (copy : NoScopedCopies g op) :
    Positioned g (Typing.result g f op ok) :=
  old.advance scope_ header homes types reads.positionUse open_ copy

end Vive.Core.Typing
