-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions.Calls
import Vive.Core.Typing.Rules
import Vive.Core.Reference.CallCustody
import Vive.Core.Requirements.Closure

namespace Vive.Core.Native
namespace Transfers
open Reference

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

private theorem numbered {plans : List (List Nat)} (h : route ∈ plans) : plans[plans.idxOf route]? = some route := by
  induction plans with
  | nil => cases h
  | cons x tail ih =>
    by_cases eq : x = route
    · simp [eq]
    · have diff : (x == route) = false := by simpa using eq
      simpa [List.idxOf_cons,diff] using ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))

/-- The emitted jump targets a real exit. Its statements release exactly
    the unpassed positions in the order supplied by the checker. -/
theorem faultLabel {e : Emitter} (table : e.cleanups code = .ok plans) (built : e.faultExits plans = .ok exits)
    (site : (instr,pc) ∈ code) (fault : instr.faultArgs e.faulty = some passed) :
    let route := (e.proc.unwindAt pc).filter fun i => !passed.contains i
    ∃ label drops, e.faultJump plans pc passed = .ok (.jump label) ∧
      route.mapM (fun i => do return e.disposeValue (← e.typeAt i) (e.place i)) = (.ok drops : Result _) ∧
      C.Statement.mark label ++ " " ++ String.intercalate " " (drops ++ ["return -1;"]) ∈ exits := by
  obtain ⟨route,called,ticket⟩ := (collected table).2 _ site passed fault
  have fetch : e.cleanup pc passed = .ok route := ticket
  have shape : (e.proc.unwindAt pc).filter (fun i => !passed.contains i) = route := by
    unfold Emitter.cleanup at fetch
    split at fetch
    · rename_i slots hit
      simp only [CheckedProc.unwindAt,hit,Option.getD_some]
      exact Except.ok.inj fetch
    · contradiction
  obtain ⟨exit_,member,emit⟩ := Requirements.mapM_member built
    ((List.mem_zipIdx_iff_getElem? (x := (route,plans.idxOf route))).mpr (numbered called))
  obtain ⟨drops,rendered,marker⟩ := Result.bind_ok emit
  refine ⟨"F" ++ toString (plans.idxOf route),drops,?_,shape ▸ rendered,?_⟩
  · simp [Emitter.faultJump,fetch,bind,Except.bind,pure,Except.pure]
  · rw [←Except.ok.inj marker] at member
    exact member

/-- A recorded context identifies all live owning homes at the site.
    Filtering gives each of the caller's surviving owners exactly once.
    Reference suspends these same slots without changing their payloads. -/
theorem faultOwners (recorded : Typing.Recorded g q pc state) (passed : List Nat) (s : Slots) :
    let route := (q.unwindAt pc).filter fun i => !passed.contains i
    route.Nodup ∧ (∀ i ∈ route, (moveArgs s passed)[i]?.join = s[i]?.join) ∧
      ∀ pair ∈ state.frame.toList.zipIdx, let (held,i) := pair
        (i ∈ route ↔ i ∉ passed ∧ (g.ty i).owns ∧ (Typing.occupied held ∨ (held matches .partitioned _ true))) := by
  refine ⟨List.filter_sublist.nodup recorded.2.2.1,?_,?_⟩
  · intro i kept
    have outside : i ∉ passed := by simpa using (List.mem_filter.mp kept).2
    rw [CallCustody.saved_slot,if_neg outside]
  · rintro ⟨held,i⟩ known
    have h := (recorded.2.2.2.2 _ known).2.2
    simpa only [List.mem_filter,Bool.not_eq_true',List.contains_iff_mem,Bool.eq_false_iff,ne_eq,
      and_comm] using and_congr (Iff.rfl (a := i ∉ passed)) h

end Transfers
end Vive.Core.Native
