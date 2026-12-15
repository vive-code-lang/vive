-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Provenance
import Vive.Core.Dependents.Closure

namespace Vive.Core.Spawn

def Calls (qs : List CheckedProc) (caller callee : String) :=
  ∃ q ∈ qs, q.decl.name = caller ∧ ∃ sites, q.callSites = .ok sites ∧ ∃ ts, (callee,ts) ∈ sites

/-- Authority follows a checked call or any implementation of a declared method. -/
inductive Needs (p : Checked) : String → Prop
  | local_ (mem : q ∈ p.procs) (bound : direct q) : Needs p q.decl.name
  | call (edge : Calls p.procs n k) (child : Needs p k) : Needs p n
  | method (edge : CallPolicy.Methods.Dispatch p.methods n k) (child : Needs p k) : Needs p n

private theorem collected (done : CallPolicy.collect (fun _ s => pure s) qs () es = .ok ((),edges)) :
    (n,k) ∈ edges ↔ (n,k) ∈ es ∨ Calls qs n k := by
  induction qs generalizing es with
  | nil => cases done; simp [Calls]
  | cons q qs ih =>
    rw [CallPolicy.collect,pure_bind] at done
    obtain ⟨sites,read,next⟩ := Result.bind_ok done
    rw [ih next]
    simp [Calls,read,Prod.exists,and_assoc,and_comm,or_assoc,or_comm,or_left_comm]

private theorem seeded : n ∈ roots p ↔ ∃ q ∈ p.procs, direct q ∧ q.decl.name = n := by
  simp [roots,List.mem_filterMap]

/-- The authority reported by the graph walk is the least such requirement. -/
theorem required_iff (done : required p = .ok names) : n ∈ names ↔ Needs p n := by
  simp only [required,pure_bind] at done
  split at done
  · rename_i empty
    cases done
    rw [List.isEmpty_iff] at empty
    constructor
    · simp
    · intro h
      induction h with
      | local_ mem b => simpa [empty] using seeded.mpr ⟨_,mem,b,rfl⟩
      | call _ _ ih | method _ _ ih => simp at ih
  obtain ⟨⟨⟨⟩,es⟩,graph,solved⟩ := Result.bind_ok done
  have edges (a b) : (a,b) ∈ es ↔ CallPolicy.Methods.Dispatch p.methods a b ∨ Calls p.procs a b := by
    rw [collected graph,CallPolicy.Methods.dispatch_iff]
  cases Except.ok.inj solved
  constructor
  · intro hit
    refine Dependents.generated (P := Needs p) hit ?_ ?_
    · intro a ha
      obtain ⟨q,mem,b,rfl⟩ := seeded.mp ha
      exact .local_ mem b
    · intro a b e child
      rcases (edges a b).mp e with h | h
      · exact .method h child
      · exact .call h child
  · obtain ⟨start,step⟩ := Dependents.closed es (roots p)
    intro h
    induction h with
    | local_ mem b => exact start _ (seeded.mpr ⟨_,mem,b,rfl⟩)
    | call e _ ih => exact step _ _ ((edges _ _).mpr (.inr e)) ih
    | method e _ ih => exact step _ _ ((edges _ _).mpr (.inl e)) ih

theorem authorized (ok : check p = .ok ()) (mem : q ∈ p.procs) (h : Needs p q.decl.name) :
    q.decl.spawn? ≠ some false := by
  obtain ⟨names,done,ok⟩ := Result.bind_ok ok
  have hit := (required_iff done).mpr h
  have used : ¬names.isEmpty := fun h => Std.HashSet.not_mem_of_isEmpty h hit
  simp only [if_neg used] at ok
  split at ok
  · contradiction
  · rename_i none_
    have safe := List.find?_eq_none.mp (Option.eq_none_iff_forall_not_mem.mpr none_) q mem
    simpa [Std.HashSet.mem_iff_contains.mp hit] using safe

end Vive.Core.Spawn

namespace Vive.Core

theorem check_spawn (done : check p = .ok out) (mem : q ∈ out.procs) (uses : Spawn.Needs out q.decl.name) :
    q.decl.spawn? ≠ some false := by
  obtain ⟨unit,ready,rfl⟩ := check_prepared done
  unfold check withChecked withCheckedBindings at done
  obtain ⟨_,_,_,granted,_⟩ := Admission.checked_graph done ready
  exact Spawn.authorized granted mem uses

end Vive.Core
