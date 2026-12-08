-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs
import Vive.Core.Check.Names

namespace Vive.Core.ScalarInputs

private theorem collected {val : α} {pc : Nat} {init : List α} {xs : List Nat}
    {f : (i : Nat) → i ∈ xs → List α → Id (ForInStep (List α))}
    (start : val ∈ init ∨ pc ∈ xs)
    (next : ∀ i h old, ∃ fresh, f i h old = .yield fresh ∧ (val ∈ old ∨ i = pc → val ∈ fresh)) :
    val ∈ Id.run (forIn' xs init f) := by
  induction xs generalizing init with
  | nil => simpa using start
  | cons x rest ih =>
    obtain ⟨fresh,eq,pass⟩ := next x (by simp) init
    rw [List.forIn'_cons,eq]
    apply ih
    · obtain old | here := start
      · exact .inl (pass (.inl old))
      obtain same | later := List.mem_cons.mp here
      · exact .inl (pass (.inr same.symm))
      exact .inr later
    exact fun i h old => next i (by simp [h]) old

theorem repeated_candidate (hit : q.code[(pc : Nat)]? = some (.step (.call n ts args ws) y z))
    (repeated : ¬args.Nodup) :
    (pc,ProcInstance.mk n ts,args) ∈ candidateCalls q count first := by
  obtain ⟨bound,fetch⟩ := Array.getElem?_eq_some_iff.mp hit
  simp only [candidateCalls,Std.Range.forIn'_eq_forIn'_range',Id.run,bind,pure,List.mem_reverse]
  apply collected (pc := pc)
  · simp [bound]
  intro i valid prev
  by_cases same : i = pc
  · subst i
    simp [fetch,allDistinct_iff,repeated]
    exact ⟨_,rfl,by simp⟩
  simp only [same,or_false]
  split <;> first | refine ⟨prev,rfl,id⟩ | split
  · exact ⟨prev,rfl,id⟩
  exact ⟨_,rfl,fun h => List.mem_cons_of_mem _ h⟩

end Vive.Core.ScalarInputs
