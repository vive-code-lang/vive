-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Worklist
import Vive.Core.Reference.Provider.Requires

/-! Checking whether a procedure can reach a forbidden instruction
    when a set of callees is known to refuse. The executable checker
    queries both branches for other operations. Repeated destinations
    and back edges cost membership probes but no repeated transfers. -/
namespace ViveProofs.Cost.Provider

open Vive.Core
open Vive.Core.Reference.Provider.Requires
open Vive.Analysis.Reachable

private theorem total (cut : List String) (q : CheckedProc) (pc : Nat) :
    ∃ ys, successors cut q pc = .ok ys := by
  unfold successors
  split <;> exact ⟨_,rfl⟩

private theorem support (cut : List String) (q : CheckedProc) :
    Worklist.Supported (successors cut q) (List.range q.code.size) := by
  intro pc nz
  rw [List.mem_range]
  by_cases valid : pc < q.code.size
  · exact valid
  simp [Worklist.degree,successors,Array.getElem?_eq_none (by omega : q.code.size ≤ pc),Except.toOption] at nz

private theorem degree (cut : List String) (q : CheckedProc) (pc : Nat) :
    Worklist.degree (successors cut q) pc ≤ 2 := by
  unfold Worklist.degree successors
  split <;> simp [Except.toOption]
  split <;> simp

/-- Whether `avoids?` returns a certificate or declines, its worklist
    uses at most `1 + 2*n` probes and holds at most `1 + n` pending PCs.
    The final predicate scan ranges over the distinct reached PCs. The
    bounds apply even if an index is out of range. They count operations
    separately from the cost of cut membership or the supplied predicate. -/
theorem avoids_work (cut : List String) (q : CheckedProc) (forbidden : Instr → Bool) :
    ∃ pcs, ∃ ran : reachableFromRoots [0] (successors cut q) = .ok pcs,
      Worklist.Bounded ran (1 + q.code.size * 2) (1 + q.code.size) ∧
      (avoids? cut q forbidden).isSome = pcs.all (fun pc => !(q.code[pc]?.any forbidden)) := by
  obtain ⟨pcs,ran⟩ := Worklist.finite (roots := [0]) (total cut q) (support cut q)
  refine ⟨pcs,ran,by simpa using Worklist.bound ran (support cut q) (degree cut q),?_⟩
  unfold avoids?
  split
  · simp_all
  · rename_i xs scan
    have eq := Except.ok.inj (ran.symm.trans scan)
    subst xs
    split <;> simp_all

/-- The bounded checker decides precisely whether all reachable
    instructions avoid the predicate in the cut control-flow graph. -/
theorem avoids_iff (cut : List String) (q : CheckedProc) (forbidden : Instr → Bool) :
    (avoids? cut q forbidden).isSome = true ↔
    ∀ pc, Reaches cut q pc → ∀ ins, q.code[pc]? = some ins → forbidden ins = false := by
  obtain ⟨pcs,ran,_,agrees⟩ := avoids_work cut q forbidden
  have reach := (reachableFromRoots_exact ran).2.1
  rw [agrees,List.all_eq_true]
  simp only [reach]
  apply forall_congr'; intro i
  apply forall_congr'; intro hi
  cases q.code[i]? <;> simp

end ViveProofs.Cost.Provider
