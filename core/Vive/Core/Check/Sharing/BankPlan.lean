-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.BankEffects
import Vive.Analysis.Reachable
import Vive.Core.Result.Lists

/-! A cached bank plan is closed under forwarding even if the graph
    traversal stops at positions certified by a preceding call. -/
namespace Vive.Core.BankEffects

abbrev Seen := Std.HashSet Formal

def Closed (p : Checked) (seen : Seen) :=
  ∀ k ∈ seen, ∃ children, forwarding p.methods (index p.proceduresByName) k = .ok children ∧
    ∀ child ∈ children, child ∈ seen

def Plan (p : Checked) (seed : Formal) := ∃ seen, seed ∈ seen ∧ Closed p seen

private theorem inserted (xs : List Formal) (acc last : Seen)
    (run : forIn xs acc (fun x next => pure (.yield (next.insert x))) = (Except.ok last : Result Seen)) (key) :
    key ∈ last ↔ key ∈ acc ∨ key ∈ xs := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.forIn_nil] at run
    cases run; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,step,run⟩ := Result.bind_ok run
    cases step
    rw [ih (acc.insert x) run,Std.HashSet.mem_insert]
    simp only [List.mem_cons,beq_iff_eq]
    grind

theorem Closed.extend {seen last : Seen} (old : Closed p seen)
    (found : shared p.methods (index p.proceduresByName) key seen.contains = .ok reached)
    (run : forIn reached seen (fun x next => pure (.yield (next.insert x))) = (Except.ok last : Result Seen)) :
    Closed p last ∧ Plan p key := by
  obtain ⟨_,reachable,edges⟩ := Analysis.Reachable.reachableFromRoots_exact found
  have union := inserted reached seen last run
  have closed : Closed p last := by
    intro k member
    by_cases saved : k ∈ seen
    · obtain ⟨xs,read,all⟩ := old _ saved
      exact ⟨xs,read,fun i hi => (union i).mpr (.inl (all _ hi))⟩
    have fresh := ((union k).mp member).resolve_left saved
    obtain ⟨xs,read,all⟩ := edges k fresh
    have absent : ¬seen.contains k := fun h => saved (Std.HashSet.mem_iff_contains.mpr h)
    simp only [absent,↓reduceIte] at read
    exact ⟨xs,read,fun i hi => (union i).mpr (.inr (all _ hi))⟩
  exact ⟨closed,last,(union _).mpr (.inr ((reachable _).mpr (.root (by simp)))),closed⟩

end Vive.Core.BankEffects

