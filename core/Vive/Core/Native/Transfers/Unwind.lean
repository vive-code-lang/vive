-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions.Calls
import Vive.Core.Typing.Rules
import Vive.Core.Reference.CallFrame
import Vive.Analysis.ListCounts
import Vive.Core.Result.Lists

namespace Vive.Core.Native
namespace Transfers
open Reference

/-- Grouping effects leaves every selected slot in its original position. -/
theorem faultGroups_order [BEq α] (homes : Nat → α) (route : List Nat) :
    (faultGroups homes route).flatMap Prod.snd = route := by
  induction route with
  | nil => rfl
  | cons i rest ih =>
    change (faultGroups.add homes i (faultGroups homes rest)).flatMap Prod.snd = _
    have step (gs : List (α × List Nat)) :
        (faultGroups.add homes i gs).flatMap Prod.snd = i :: gs.flatMap Prod.snd := by
      cases gs with
      | nil => rfl
      | cons head tail =>
        rcases head with ⟨p, fields⟩
        simp only [faultGroups.add]
        split <;> simp
    rw [step, ih]

private theorem added (run : Emitter.cleanups.add e initial site = .ok later) :
    (∀ route ∈ initial, route ∈ later) ∧ ∀ passed, site.1.faultArgs e.faulty = some passed →
      ∃ route ∈ later, e.cleanup site.2 passed = .ok route := by
  unfold Emitter.cleanups.add at run
  cases needs : site.1.faultArgs e.faulty <;> simp only [needs] at run
  · cases Except.ok.inj run
    exact ⟨fun _ h => h,fun _ h => by cases h⟩
  · obtain ⟨route,ok,put⟩ := Result.bind_ok run
    cases Except.ok.inj put
    refine ⟨fun _ h => ?_,fun _ h => ?_⟩
    · split <;> simp [h]
    · cases Option.some.inj h
      refine ⟨route,?_,ok⟩
      split <;> simp_all

private theorem collected {e : Emitter} {code : List (Instr × Nat)}
    (run : code.foldlM (Emitter.cleanups.add e) initial = .ok plans) :
    (∀ route ∈ initial, route ∈ plans) ∧ ∀ site ∈ code, ∀ passed, site.1.faultArgs e.faulty = some passed →
      ∃ route ∈ plans, e.cleanup site.2 passed = .ok route := by
  induction code generalizing initial with
  | nil => cases run; simp
  | cons x rest ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,inserted,more⟩ := Result.bind_ok run
    obtain ⟨kept,first⟩ := added inserted
    obtain ⟨retain,others⟩ := ih more
    refine ⟨fun _ h => retain _ (kept _ h),?_⟩
    intro pair member args needs
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨route,known,h⟩ := first _ needs
      exact ⟨route,retain _ known,h⟩
    · exact others _ later _ needs

/-- The emitted jump targets a real exit. Its statements release exactly
    the unpassed positions in the checked site's cleanup order. -/
theorem faultLabel {e : Emitter} (table : e.cleanups code = .ok plans) (built : e.faultExits plans = .ok exits)
    (site : (instr,pc) ∈ code) (fault : instr.faultArgs e.faulty = some passed) :
    let route := Cleanup.prioritize (e.proc.prioritiesAt pc) ((e.proc.unwindAt pc).filter fun i => !passed.contains i)
    let plan := e.faultPlan pc route
    ∃ label drops, e.faultJump plans pc passed = .ok (.jump label) ∧
      (faultGroups (plan.homeOf e.faultHomes) route).flatMap Prod.snd = route ∧
      e.faultDrops e.faultHomes plan = .ok drops ∧
      C.Statement.mark label ++ " " ++ String.intercalate " " (drops ++ ["return -1;"]) ∈ exits := by
  obtain ⟨route,called,ticket⟩ := (collected table).2 _ site passed fault
  have fetch : e.cleanup pc passed = .ok route := ticket
  have shape : e.faultPlan pc (Cleanup.prioritize (e.proc.prioritiesAt pc)
      ((e.proc.unwindAt pc).filter fun i => !passed.contains i)) = route := by
    unfold Emitter.cleanup at fetch
    split at fetch
    · rename_i slots hit
      simp only [CheckedProc.unwindAt,hit,Option.getD_some]
      have order (xs : List Nat) :
          (if xs matches _::_::_ then Cleanup.prioritize (e.proc.prioritiesAt pc) xs else xs) =
            Cleanup.prioritize (e.proc.prioritiesAt pc) xs := by
        match xs with
        | [] => exact (Cleanup.prioritize_perm _ []).eq_nil.symm
        | [x] => exact (Cleanup.prioritize_perm _ [x]).eq_singleton.symm
        | _::_::_ => rfl
      rw [←order]
      exact Except.ok.inj fetch
    · contradiction
  obtain ⟨exit_,member,emit⟩ := Result.mapM_keeps built
    ((List.mem_zipIdx_iff_getElem? (x := (route,plans.idxOf route))).mpr (Analysis.ListCounts.at_index called))
  obtain ⟨drops,rendered,marker⟩ := Result.bind_ok emit
  refine ⟨"F" ++ toString (plans.idxOf route),drops,?_,faultGroups_order ..,shape ▸ rendered,?_⟩
  · simp [Emitter.faultJump,fetch,bind,Except.bind,pure,Except.pure]
  · rw [←Except.ok.inj marker] at member
    exact member

/-- A recorded context identifies all live owning homes at the site.
    Filtering gives each of the caller's surviving owners exactly once.
    Reference suspends these same slots without changing their payloads. -/
theorem faultOwners (recorded : Typing.Recorded g q pc state) (passed : List Nat) (s : Slots) :
    let route := Cleanup.prioritize (q.prioritiesAt pc) ((q.unwindAt pc).filter fun i => !passed.contains i)
    route.Nodup ∧ (∀ i ∈ route, (moveArgs s passed)[i]?.join = s[i]?.join) ∧
      ∀ pair ∈ state.frame.toList.zipIdx, let (held,i) := pair
        (i ∈ route ↔ i ∉ passed ∧ (g.ty i).owns ∧ (Typing.occupied held ∨ (held matches .partitioned _ true))) := by
  have perm := Cleanup.prioritize_perm (q.prioritiesAt pc) ((q.unwindAt pc).filter fun i => !passed.contains i)
  refine ⟨perm.nodup_iff.mpr (List.filter_sublist.nodup recorded.2.2.1),?_,?_⟩
  · intro i kept
    have outside : i ∉ passed := by simpa using (List.mem_filter.mp (perm.mem_iff.mp kept)).2
    rw [moveArgs_join,if_neg outside]
  · rintro ⟨held,i⟩ known
    have h := (recorded.2.2.2.2 _ known).2.2
    simpa only [perm.mem_iff,List.mem_filter,Bool.not_eq_true',List.contains_iff_mem,Bool.eq_false_iff,ne_eq,
      and_comm] using and_congr (Iff.rfl (a := i ∉ passed)) h

end Transfers
end Vive.Core.Native
