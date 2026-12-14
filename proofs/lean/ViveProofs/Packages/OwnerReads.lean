-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StorageInputs.Permissions
import Vive.Core.ScalarInputs.Requests

namespace Vive.Core.StorageInputs

private theorem noChange (ok : (changes p q shared).contains i = false) :
    q.code.findIdx? (fun ins => (writes (loans p q.decl shared) ins).contains i) = none := by
  apply Array.findIdx?_eq_none_iff.mpr
  simpa [changes,Std.HashSet.contains_ofList,List.mem_flatMap] using ok

private theorem fromIndex (ok : permits (checked p arena) (n,i)) :
    ∃ q, (ScalarInputs.Forwarding.indexed p).find? n = some q ∧ (checkedSlots p q arena)[i]? = some true := by
  change ∃ q, p.proceduresByName[n]? = some q ∧ _
  rw [Checked.proceduresByName_eq]
  simp only [permits,checked,Checked.indexByName_eq] at ok
  change ((p.findProc? n).map _).any _ = true at ok
  cases hit : p.findProc? n with
  | none => rw [hit] at ok; contradiction
  | some q => rw [hit] at ok; exact ⟨q,rfl,beq_iff_eq.mp ok⟩

private theorem verified (ok : (ScalarInputs.forwardingPlan p key (.indexed p)).all (permits (checked p arena))) :
    violation? (.indexed p) key arena = none := by
  unfold violation?
  apply List.findSome?_eq_none_iff.mpr
  rintro ⟨n,i⟩ reached
  obtain ⟨q,found,read⟩ := fromIndex (List.all_eq_true.mp ok _ reached)
  simp only [found,Option.get!_some,Id.run,pure]
  simp only [checkedSlots,Array.getElem?_mapIdx,List.getElem?_toArray] at read
  cases slot : q.decl.args[i]? with
  | none => simp [slot] at read
  | some s =>
    have real : q.decl.args[i]! = s := by simp [List.getElem!_eq_getElem?_getD,slot]
    by_cases h : (q.decl.isMethod || q.decl.nativeLeaf.isSome) = true
    · simp only [h,if_true] at read ⊢
      simp [slot] at read
      simp [real,read.1,read.2]
    · simp only [h,if_false] at read ⊢
      simp [slot] at read
      simp only [real,read.1,Bool.false_eq_true,if_false,noChange read.2]
      rfl

private theorem publication_reviewed (ok : ({} : Reader p).preserves q (candidates (.indexed p) q) width i) :
    review (.indexed p) q i = none := by
  unfold review
  split
  · rfl
  · rename_i possible
    change (if (candidates (.indexed p) q).slots.get.any (fun slots => !slots.contains i)
      then true else _) = true at ok
    rw [if_neg possible] at ok
    split at ok
    · contradiction
    · exact Option.isNone_iff_eq_none.mp ok
    · apply verified
      rw [← ScalarInputs.Forwarded.plan_eq]
      exact ok

/-- Both publication paths establish the same plan as a declared read. -/
theorem published (h : r ∈ permissions ({} : Reader p) q) :
    ∃ s, q.decl.args[r.position]? = some s ∧ s.live ∧ s.ty.owns ∧
      !exclusive q.decl s ∧ ReadPlan (.indexed p) q r.position := by
  obtain ⟨⟨s,i⟩,slot,passed⟩ := List.mem_filterMap.mp h
  simp [guard,and_assoc,Option.bind_eq_some,eligible,ownedInput,permission?] at passed
  obtain ⟨live,owns,_,role,checked,_,rfl⟩ := passed
  exact ⟨s,List.mk_mem_zipIdx_iff_getElem?.mp slot,live,owns,by simpa using role,
    reviewed (publication_reviewed checked)⟩

end Vive.Core.StorageInputs
