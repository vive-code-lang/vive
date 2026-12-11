-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Terminal
import Vive.Core.Typing.Faults

/-!
# A reached fault is in the static fault set

The instruction that raises a fault is a direct seed. Every
saved caller depends on the next name in the reached call stack.
The root therefore belongs to every set covering these causes.
-/
namespace Vive.Core.Reference.Provider

private theorem fromFrames (covers : ∀ q ∈ p.procs, Typing.Faults.Covers names q)
    (mem : root ∈ p.procs) (path : SavedPath p policy supplied root initial proc xs stack) :
    proc ∈ p.procs ∧ (proc.decl.name ∈ names → root.decl.name ∈ names) := by
  induction path with
  | root => exact ⟨mem,id⟩
  | push _ _ call _ found _ ih =>
    refine ⟨List.mem_of_find?_eq_some found,fun child => ih.2 ?_⟩
    have eq := List.find?_some found
    rw [beq_iff_eq.mp eq,Std.HashSet.mem_iff_contains] at child
    exact (covers _ ih.1).events _ (Array.mem_toList.mpr (Array.mem_of_getElem? call)) (by dsimp only [Instr.faultArgsWith]; simp [child])

theorem Execution.fault_covered (covers : ∀ q ∈ p.procs, Typing.Faults.Covers names q) (mem : root ∈ p.procs)
    (run : Execution p policy oracle (Machine.frame root args) [] m h (.fault why) n k) : root.decl.name ∈ names := by
  obtain ⟨f,_,_,_,pre,site⟩ := run.fault_site
  have supply : Supplies p oracle (fun _ _ _ _ => True) := by simp [Supplies]
  obtain ⟨_,saved,_⟩ := pre.current supply
  obtain ⟨active,carry⟩ := fromFrames covers mem saved
  exact carry ((covers _ active).events _ (Array.mem_toList.mpr (Array.mem_of_getElem? site)) rfl)

theorem Execution.fault_potential (found : Machine.findProc p name = .ok q)
    (run : Execution p policy oracle (Machine.frame q args) [] m h (.fault why) n k) : name ∈ Typing.Faults.potential p := by
  have lookup := resolved found
  have eq := List.find?_some lookup
  rw [← beq_iff_eq.mp eq]
  exact run.fault_covered (Typing.Faults.potential_covers p) (List.mem_of_find?_eq_some lookup)

end Vive.Core.Reference.Provider
