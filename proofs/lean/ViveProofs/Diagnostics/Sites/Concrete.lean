-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Assembly
import ViveProofs.Diagnostics.Sites.Pruned
import ViveProofs.Diagnostics.Sites.Checked

/-! The Reference host lowers its input through a concrete image and
    ordinary rechecking. Recover that image and the precise checked
    worker before the lexical scope was restored. -/
namespace ViveProofs.Diagnostics.Sites
open Vive.Core

structure Recheck (input : Checked) (root : String) (instances : List ProcInstance) where
  keys : List (Keys.Kind × Ty)
  requested : KeyLower.requests input instances = .ok keys
  image : KeyLower.ConcreteImage
  built : KeyLower.ConcreteImage.build input root instances keys = .ok image
  graph : Checked
  accepted : image.recheck = .ok graph

theorem instances (done : KeyLower.lowerInstances p root all false extra = .ok result) :
    ∃ s : Recheck p root all, s.image.named = result.2 ∧ Retains s.graph.procs result.1.procs := by
  unfold KeyLower.lowerInstances at done
  obtain ⟨keys,req,done⟩ := Result.bind_ok done
  simp only [Bool.false_and,Bool.false_eq_true,ite_false,pure_bind] at done
  obtain ⟨image,built,done⟩ := Result.bind_ok done
  obtain ⟨graph,accepted,done⟩ := Result.bind_ok done
  refine ⟨⟨keys,req,image,built,graph,accepted⟩,?_⟩
  have finish (g t : Checked) (ran : image.prune p g root extra = .ok t) (same : g.procs = graph.procs) :
      Retains graph.procs t.procs := by rw [← same]; exact pruned ran
  cases edits : p.residentEdits.isEmpty <;> simp only [edits,Bool.false_eq_true,↓reduceIte] at done
  all_goals
    repeat' first
      | solve
        | obtain ⟨t,ran,done⟩ := Result.bind_ok done
          have facts := finish _ t ran rfl
          cases done
          exact ⟨rfl,facts⟩
      | obtain ⟨_,_,done⟩ := Result.bind_ok done
      | split at done
      | dsimp only at done

theorem keys (done : lowerKeys p root = .ok target) :
    ∃ all, KeyLower.concreteInstances p root = .ok all ∧
      ∃ s : Recheck p root all, Retains s.graph.procs target.procs := by
  unfold lowerKeys at done
  obtain ⟨all,resolve,done⟩ := Result.bind_ok done
  obtain ⟨pair,compiled,done⟩ := Result.bind_ok done
  cases done
  obtain ⟨src,_,records⟩ := instances compiled
  exact ⟨all,resolve,src,records⟩

/-- The reference refusal used for a native assembly leaf cannot be
    the source of a fault. A faulting worker is an unedited member. -/
theorem declined {g : Checked} {pc : Nat} (member : q ∈ g.declineAssembly.procs)
    (fault_ : q.code[pc]? = some .fault) : q ∈ g.procs := by
  obtain ⟨p,found,rfl⟩ := List.mem_map.mp member
  by_cases asm : p.decl.isAssembly
  · rw [(CheckedProc.assembly_declined asm).2] at fault_
    have bad := Array.mem_of_getElem? fault_
    simp at bad
  · rw [CheckedProc.assembly_kept asm]
    exact found

end ViveProofs.Diagnostics.Sites
