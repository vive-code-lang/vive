-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Sharing.Banks
import Vive.Core.Check.Sharing.Guarded
import Vive.Core.Check.Frames

/-! Each previously inspected argument supplies the certificate
    for a later use of the same formal, including another caller. -/
namespace Vive.Core.ScalarInputs
open Result Typing

private theorem required (good : acceptsReadOnly p p.proceduresByName[n]! i (.indexed p))
    (q : CheckedProc) (found : p.findProc? n = some q) : ReadPlan p (n,i) := by
  have byName : p.proceduresByName[n]? = some q := (Contracts.indexed _ _).trans found
  simp only [getElem!_def,byName] at good
  have eq := (findDecl?_member found).2
  change q.decl.name = n at eq
  rw [←eq]
  apply accepts_plan (by rw [eq]; exact found) (indexed_lookup p)
  simpa using good

private theorem checked {xs : List α} {f : β → α → Result β}
    (run : xs.foldlM f init = .ok out) (member : x ∈ xs) :
    ∃ prior next, f prior x = .ok next := by
  induction xs generalizing init with
  | nil => cases member
  | cons y ys ih =>
    obtain ⟨_,first,rest⟩ := bind_ok run
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_,_,first⟩
    · exact ih rest later

theorem repeated_candidate (hit : q.code[(pc : Nat)]? = some (.step (.call n ts args ws) y z))
    (repeated : ¬args.Nodup) :
    ({pc,target:=⟨n,ts⟩,args} : CandidateCall) ∈ candidateCalls q first := by
  exact List.mem_filterMap.mpr ⟨(.step (.call n ts args ws) y z,pc),
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit),by simp [repeated]⟩

/-- Each repeated actual checks either the auxiliary bank of its view or
    preservation of the value at this formal position. -/
theorem repeated_plan (p : Checked) (scan : checkCalls p sources = .ok ())
    (len : p.procs.length = sources.length) (member : q ∈ p.procs)
    (hit : q.code[(pc : Nat)]? = some (.step (.call name ts args ws) y z))
    (pos : (slot,index) ∈ args.zipIdx) (many : 1 < args.count slot) :
    if ((env p q.decl {}).ty slot).isView then
      BankEffects.needsSelection p q.decl ts = false → BankEffects.Plan p (⟨name,ts⟩,index)
    else ∀ f, p.findProc? name = some f → ReadPlan p (name,index) := by
  rw [←List.map_fst_zip (Nat.le_of_eq len)] at member
  obtain ⟨⟨q,src⟩,mem,rfl⟩ := List.mem_map.mp member
  have again : ¬args.Nodup := fun h => Nat.not_lt_of_ge (Vive.Analysis.ListCounts.nodup_iff.mp h slot) many
  let view := ((env p q.decl {}).ty slot).isView
  have chosen : ⟨slot,index,if view then .shareBank else .readValue⟩ ∈
      candidateArguments (ValueInputs.bodyScope q.decl).slots.toArray src.slotCount args := by
    simp only [candidateArguments,@decide_eq_false _ (decideDistinct args) again,Bool.false_eq_true,if_false]
    have same : view = ((ValueInputs.bodyScope q.decl).slots.toArray[slot]!).ty.isView := by
      rw [Admission.bodyScope_type]
      cases h : q.decl.slots[slot]? <;> simp [view,env,Env.ty,Env.slot,getElem!_def,h]
    rw [same]
    exact List.mem_filterMap.mpr ⟨(slot,index),pos,if_pos (decide_eq_true many)⟩
  unfold checkCalls at scan
  obtain ⟨_,outer,_⟩ := bind_ok scan
  rw [Analysis.Indexed.foldPairsM_unindexed] at outer
  simp only [←map_eq_pure_bind,List.forIn_yield_eq_foldlM,id_map'] at outer
  obtain ⟨_,_,calls⟩ := checked outer mem
  have test := repeated_candidate (first:=src.slotCount) hit again
  simp only [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem test),Bool.false_eq_true,if_false,pure_bind] at calls
  obtain ⟨_,_,checks⟩ := checked calls test
  simp only [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem chosen),Bool.false_eq_true,if_false,pure_bind] at checks
  obtain ⟨seen,_,h⟩ := checked checks chosen
  unfold view at h
  split <;> rename_i role <;> simp only [role,Bool.false_eq_true,if_true,if_false] at h
  · split at h
    · rename_i defer
      exact fun known => Bool.noConfusion (defer.symm.trans known)
    have closed := seen.banks.property.closed
    split at h
    · rename_i cached
      exact fun _ => ⟨_,Std.HashSet.mem_iff_contains.mpr cached,closed⟩
    split at h <;> try contradiction
    rename_i more ran
    obtain ⟨ok,first⟩ := Analysis.Reachable.extendFromRoots_closed closed ran
    exact fun _ => ⟨more,Std.HashSet.mem_toList.mp (first List.mem_cons_self),ok⟩
  split at h
  · rename_i cached
    exact required (seen.scalars.get (name,index) cached).down
  split at h <;> try contradiction
  rename_i allowed
  exact required allowed

end Vive.Core.ScalarInputs
