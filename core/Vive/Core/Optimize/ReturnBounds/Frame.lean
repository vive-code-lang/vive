-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.CallIndexProof
import Vive.Core.Range.Restoration
import Vive.Core.Reference.Preparation
import Vive.Core.ReferenceHistory

/-! Relate returned formals to caller slots and retain certified inputs
    through window restoration and repeated actual arguments. -/
namespace Vive.Core.ReturnBounds
open Reference

theorem actual_slot (hit : actual? args j = some i) (saved returned : Slots)
    (live : (restoreArgs saved args returned)[i]?.join = some v) : returned[j]?.join = some v := by
  simp only [actual?,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some,Option.some.injEq] at hit
  obtain ⟨a,found,_,last,rfl⟩ := hit
  have outside : a ∉ args.drop (j+1) := by
    intro h
    simp [guard,List.contains_iff_mem,h] at last
  obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp found
  have cut : args.take j ++ a :: args.drop (j+1) = args := by
    rw [← eq,← List.drop_eq_getElem_cons inside,List.take_append_drop]
  have bound : a < saved.size := by
    by_cases h : a < saved.size
    · exact h
    have missing : (restoreArgs saved args returned).size ≤ a := by simpa [restoreArgs_size] using Nat.le_of_not_gt h
    rw [Array.getElem?_eq_none missing] at live
    contradiction
  have assigned := Range.restore_last_actual saved returned (args.take j) (args.drop (j+1)) a bound outside
  rw [cut,List.length_take,Nat.min_eq_left (Nat.le_of_lt inside),CallInventory.value_eq_join] at assigned
  simpa [assigned] using live

/-- An input certificate establishes retention at every visited instruction
    of the selected body, including visits made before a refusal. -/
structure InputEvidence (p : Checked) (inputs : InputPlan) : Prop where
  holds : ∀ {policy name i proc start pc s}, i ∈ inputs.getD name [] →
    p.procs.find? (·.decl.name == name) = some proc → History p policy proc start pc s → s[i]? = start[i]?

theorem retained_call (evidence : InputEvidence prog inputs)
    (prepared : prepareCall s args ws = .ok (some (values,parents)))
    (found : prog.procs.find? (·.decl.name == name) = some q)
    (child : History prog policy q (entrySlots q values) ret returned)
    (outside : i ∉ inputs.writes name args) :
    (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]? := by
  apply Range.restore_preserves_slot
  intro j pair
  have kept := InputPlan.outside outside pair
  exact restore_formal prepared (List.mem_zipIdx_iff_getElem?.mp pair) (evidence.holds kept found child)

end Vive.Core.ReturnBounds
