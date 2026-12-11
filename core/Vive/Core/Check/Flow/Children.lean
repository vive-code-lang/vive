-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.Check.Flow.Lending

/-! A slice opened over the declared register bounds receives a
    child loan. Other openings use the ordinary source relationship. -/
namespace Vive.Core.Check.Flow

open Result

theorem Parents.slice (parent : Parents c g) (windows : c.decl.childWindows = g.caller.childWindows)
    (slot : (c.slot dst).origins = (g.slot dst).origins)
    (ran : transfer c pc blocked s (.openSlice dst src first count) = .ok (a,b)) :
    a = Typing.result g s (.openSlice dst src first count) true ∧ b = s := by
  have same : ChildLoans.window? c.decl src first count = ChildLoans.window? g.caller src first count := by
    simp only [ChildLoans.window?,windows]
  have raw : (c.slot dst).origins.isNone = (g.roots dst).isNone := by
    simp [Typing.Env.roots,Typing.origins,slot]
  have write : Typing.result g s (.openSlice dst src first count) true =
      s.setIfInBounds dst (Typing.writeState g (.openSlice dst src first count) dst) := by
    cases first <;> cases count <;> rfl
  simp only [transfer,bind_assoc,pure_bind,raw,same] at ran
  obtain ⟨_,_,ran⟩ := bind_ok ran
  obtain ⟨_,_,ran⟩ := bind_ok ran
  obtain ⟨_,_,ran⟩ := bind_ok ran
  obtain ⟨_,_,ran⟩ := bind_ok ran
  obtain ⟨_,_,ran⟩ := bind_ok ran
  rw [write]
  cases root : (g.roots dst).isNone <;> cases child : ChildLoans.window? g.caller src first count
  all_goals
    simp only [root,Bool.false_eq_true,↓reduceIte,child,bind_assoc,pure_bind] at ran
    simp only [Typing.writeState,root,Bool.false_eq_true,↓reduceIte,child,Typing.writeRoots,Typing.loanSource,Id.run,pure,bind]
    try exact Prod.mk.inj (Except.ok.inj ran).symm
  all_goals
    obtain ⟨v,loan,done⟩ := bind_ok ran
    rw [parent.borrow loan] at done
    exact Prod.mk.inj (Except.ok.inj done).symm

end Vive.Core.Check.Flow
