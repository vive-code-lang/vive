-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Access
import Vive.Core.Check.Flow.RecordLookup

/-! An implicit end may retire several descriptors together.
    The producer checks their parents in the resulting frame. -/
namespace Vive.Core.Check.Flow.AccessFacts

private abbrev Uses := List (IR.Role × Nat) × List Nat

private def clear (i : Nat) : StateM Uses Nat := fun xs => (i,((.clear,i)::xs.1,xs.2))

private theorem cleared (xs : List Nat) (init : Uses) :
    ((xs.mapM clear).run init).2 = (xs.reverse.map (IR.Role.clear,·) ++ init.1,init.2) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    change ((xs.mapM clear).run ((.clear,x)::init.1,init.2)).2 = _
    simp [ih]

theorem ends (xs : List Nat) : Typing.operands (.endLoans xs) = (xs.reverse.map (IR.Role.clear,·),[]) := by
  change ((xs.mapM clear).run ([],[])).2 = _
  simp only [cleared,List.append_nil]

private theorem available_end {g : Typing.Env} (ok : transfer c pc held_ s (.endLoans ids) = .ok out) :
    ∀ i ∈ ids, Free (Typing.result g s (.endLoans ids) true) i := by
  have h : Typing.edits (.endLoans ids) := rfl
  simp only [Typing.result_edits h,Typing.changes_endLoans,Typing.group_apply]
  obtain ⟨_,act,_⟩ := Result.bind_ok ok
  obtain ⟨_,scan,_⟩ := Result.bind_ok act
  refine Result.each scan ?_
  intro i prev ack ran
  simp only [fill_mark,Bool.false_eq_true,if_false] at ran
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  rename_i no
  cases ran
  exact ⟨⟨_,rfl⟩,Bool.eq_false_iff.mpr no⟩

theorem end_reads (ok : transfer c pc held_ s (.endLoans ids) = .ok out) (sep : Typing.Separates g s (.endLoans ids)) :
    Typing.Reads g s (.endLoans ids) := by
  refine ⟨?_,?_,sep,fun i h => (available_end ok i h).available⟩
  · simp [ends]
  intro pair mem
  rw [ends] at mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨.inl rfl,by intro bad; contradiction⟩

end Vive.Core.Check.Flow.AccessFacts
