-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ValueInputs

/-! Header facts shared by input admission, concrete rechecking and
    publication. Successful expansion preserves the source formals. -/
namespace Vive.Core
open Result

namespace StagedResults

inductive Origin (d : Proc) : Proc → Prop where
  | unchanged : Origin d d
  | staged {relocate : Nat → Nat} (results : List Slot) (members : results ⊆ d.args)
      (checked : d.nativeLeaf = none) (ordinary : d.isMethod = false) :
      Origin d {d with
        body, labels := d.labels.map fun (name,pc) => (name,relocate pc)
        stagedResults := results.map (·.name)
        locals := d.locals ++ results.map fun s => {s with name := workingSlot s.name}}

theorem origin (run : expand d = .ok q) : Origin d q := by
  simp only [expand,pure_bind] at run
  split at run <;> try {cases run; exact .unchanged}
  split at run <;> try {cases run; exact .unchanged}
  split at run <;> try contradiction
  rename_i allowed
  have local_ : d.nativeLeaf = none ∧ d.isMethod = false := by simpa using allowed
  split at run <;> try contradiction
  split at run <;> try contradiction
  obtain ⟨state,_,run⟩ := bind_ok run
  cases run
  let shift := fun (pc : Nat) => state.2[pc]?.getD (state.1.size + (pc - d.body.size))
  exact .staged (relocate := shift) _ (fun _ mem => (List.mem_filter.mp mem).1) local_.1 local_.2

end StagedResults

namespace ValueInputs

/-- Fresh input expansion runs after staging. An empty binding list
    leaves the staged frame intact. Otherwise the body receives copies. -/
theorem expansion (run : expand d = .ok q) :
    ∃ s, StagedResults.expand d = .ok s ∧
      (s.valueInputs = [] ∧ q = s ∨ s.nativeLeaf = none ∧ copyInputs s s.valueInputs = .ok q) := by
  obtain ⟨s,stage,run⟩ := bind_ok run
  refine ⟨s,stage,?_⟩
  simp only [pure_bind] at run
  split at run
  · exact .inl ⟨List.isEmpty_iff.mp (by assumption),(Except.ok.inj run).symm⟩
  split at run <;> try contradiction
  rename_i leaf
  split at run <;> try contradiction
  exact .inr ⟨by simpa using leaf,run⟩

/-- Changes confined to the body, its locals, output staging and exits. -/
def Preserved (d q : Proc) := q = {d with
  body := q.body, labels := q.labels, locals := q.locals,
  stagedResults := q.stagedResults, yes := q.yes, no := q.no}

private theorem staged (run : StagedResults.expand d = .ok q) : Preserved d q := by
  cases StagedResults.origin run <;> rfl

theorem expand_preserved (run : expand d = .ok q) : Preserved d q := by
  obtain ⟨s,stage,⟨_,rfl⟩|⟨_,copy⟩⟩ := expansion run
  · exact staged stage
  obtain ⟨_,_,done⟩ := bind_ok copy
  cases done
  rw [staged stage]
  rfl

theorem recheck_preserved (run : recheck d = .ok q) : Preserved d q := by
  unfold recheck at run
  split at run
  · exact staged run
  · exact expand_preserved run

end ValueInputs
end Vive.Core
