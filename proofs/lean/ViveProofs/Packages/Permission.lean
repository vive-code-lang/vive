-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.ABI
import Vive.Core.ScalarForwarding
import Vive.Core.Optimize.Inputs
namespace ViveProofs.Packages
open Vive.Core Vive.Core.Reference Vive.Compiler.Package

private theorem retained_word {p : Checked} {n : String} {q : CheckedProc} {i : Nat} {slot : Slot}
    (found : p.procs.find? (·.decl.name == n) = some q)
    (unique : ∀ x ∈ p.procs, x.decl.name = n → x = q)
    (native : q.decl.nativeLeaf = none)
    (arg : q.decl.args[i]? = some slot) (word : slot.ty = .word)
    (hit : i ∈ (InputPlan.analyze p).getD n []) :
    (n,i) ∈ ScalarInputs.planFormals (ScalarInputs.buildPlan p) := by
  let good := fun (plan : InputPlan) => i ∈ plan.getD n [] →
    (n,i) ∈ ScalarInputs.planFormals (ScalarInputs.buildPlan p)
  have add (plan : InputPlan) (k : String) (xs : List Nat) (prev : good plan)
      (new : k = n → i ∈ xs → (n,i) ∈ ScalarInputs.planFormals (ScalarInputs.buildPlan p)) :
      good (InputPlan.more plan (k,xs)) := by
    unfold InputPlan.more
    dsimp only
    split
    · exact prev
    intro member
    by_cases same : k = n
    · subst k
      simp only [Std.HashMap.getD_insert_self, List.mem_append] at member
      exact member.elim (new rfl) prev
    · apply prev
      simpa [Std.HashMap.getD_insert,same,Ne.symm same] using member
  have base : good (ByteInputs.index (ByteInputs.build p)) := by
    intro member
    exact (ByteInputs.excludes_word found arg word member).elim
  have words : good ((ScalarInputs.buildPlan p).foldl InputPlan.more (ByteInputs.index (ByteInputs.build p))) := by
    apply List.foldlRecOn _ _ base
    intro plan prev row member
    obtain ⟨k,slots⟩ := row
    apply add _ _ _ prev
    intro eq selected
    subst k
    exact List.mem_flatMap.mpr ⟨(n,slots),member,List.mem_map.mpr ⟨i,selected,rfl⟩⟩
  have all : good (InputPlan.analyze p) := by
    apply List.foldlRecOn _ _ words
    intro plan prev x member
    unfold InputPlan.boundary
    split
    · rename_i worker linked
      have diff : x.decl.name ≠ n := by
        intro same
        rw [unique x member same, native] at linked
        contradiction
      intro hi
      apply prev
      simpa [Std.HashMap.getD_insert,diff,Ne.symm diff] using hi
    · apply add _ _ _ prev
      intro eq hi
      rw [unique x member eq] at hi
      simp [List.mem_filterMap, Prod.exists, List.mk_mem_zipIdx_iff_getElem?,
        arg, word, Slot.sharedReferenceInput] at hi
  exact all hit

/-- Every additional grant preserves value and occupancy throughout the reference history. -/
theorem additional_permission {p : Checked} {n : String} {q : CheckedProc} {i : Nat}
    (found : p.procs.find? (·.decl.name == n) = some q)
    (unique : ∀ x ∈ p.procs, x.decl.name = n → x = q)
    (granted : i ∈ scalarPermissions p q ((InputPlan.analyze p).getD n []))
    (extra : i ∉ scalarPermissions p q)
    (path : History p policy q start pc s) : s[i]? = start[i]? := by
  simp [scalarPermissions,List.mem_filterMap,Prod.exists,List.mk_mem_zipIdx_iff_getElem?] at granted extra
  obtain ⟨slot,arg,⟨live,scalar⟩,fast | ordinary⟩ := granted
  · obtain ⟨word,⟨_,native⟩,member⟩ := fast
    exact ScalarInputs.planFormal_slot found (retained_word found unique native arg word member) path
  · simp [extra slot arg live scalar] at ordinary
end ViveProofs.Packages
