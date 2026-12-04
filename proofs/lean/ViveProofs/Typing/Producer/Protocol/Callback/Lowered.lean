-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Callback.Headers
import Vive.Core.Check.Declared.HomeSlices

/-! Callback ownership through source expansion, parallel wrappers and lowered slice workers. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

namespace Callback

open Check Result ExclusiveSlices

private theorem staged (done : StagedResults.expand d = .ok r) (ok : Provider d) : Provider r := by
  simp only [StagedResults.expand,pure_bind] at done
  repeat' first | split at done | contradiction | obtain ⟨_,_,done⟩ := bind_ok done
  all_goals cases done; exact ok

private theorem copied (done : ValueInputs.copyInputs d names = .ok r) (ok : Provider d) : Provider r := by
  obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
  cases done
  exact ok

private theorem value (done : ValueInputs.expand d = .ok r) (ok : Provider d) : Provider r := by
  obtain ⟨_,first,done⟩ := bind_ok done
  have prior := staged first ok
  simp only [pure_bind] at done
  split at done
  · cases done; exact prior
  split at done <;> try contradiction
  split at done <;> try contradiction
  exact copied done prior

private theorem reused (done : ValueInputs.recheck d = .ok r) (ok : Provider d) : Provider r := by
  unfold ValueInputs.recheck at done
  split at done <;> first | exact value done ok | exact staged done ok

theorem expand (done : Admission.expandInput again d = .ok r) (ok : Provider d) : Provider r := by
  cases again <;> simp only [Admission.expandInput,Bool.false_eq_true,↓reduceIte] at done
  all_goals
    split at done
    · split at done
      · cases done; exact ok
      · rename_i spec _ _; cases done; exact map_spec spec d.name d.origin d.location d.isPrivate true
    first | exact value (of_mapError done) ok | exact reused (of_mapError done) ok

theorem parallel (ok : Declared p.procs) (done : parallelProviders p [] = .ok q) : Declared q.procs := by
  intro v hit
  obtain ⟨d,mem,shape⟩ := parallel_origin done _ hit
  cases shape with
  | body eq => rw [eq]; exact ok d mem
  | forward _ _ _ _ _ _ no => exact fun _ => no

theorem installed (input : Declared ds) (h : ProcedureScope.bind ds stable = .ok scope) : Declared scope.procs := by
  rw [(ProcedureScope.bind_lexical h).ordered]
  intro q hit
  obtain ⟨d,member,rfl⟩ := List.mem_map.mp hit
  rw [ProcedureScope.installed_shape h member]
  exact input d member

private theorem edit (done : editWorker n sourceName name d kind = .ok (v,r)) (plain : Provider d) : Provider v := by
  simp only [editWorker,pure_bind] at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  split at done <;> try contradiction
  cases kind <;> cases done <;> exact plain

private theorem pair (used : Bool) (l r : Proc) (a : Provider l) (b : Provider r) :
    Declared (if used then [l,r] else []) := by
  cases used <;> simp [Declared,a,b]

private theorem pass {c : Prop} [Decidable c] {next : Result α}
    (done : (if c then Except.error reason else next) = .ok v) : next = .ok v := by
  split at done <;> first | contradiction | exact done

private theorem group_plain (run : lowerProc records scope ids edits n pairs bound d = .ok group)
    (plain : Provider d) : Declared group.members := by
  simp only [lowerProc,pure_bind] at run
  obtain ⟨_,_,run⟩ := bind_ok (pass run)
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    exact List.forall_mem_singleton.mpr plain
  have run := pass run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨worker,hdr,run⟩ := bind_ok run
  have first : Provider worker := by
    split at hdr
    · exact copied (of_mapError hdr) plain
    · cases hdr; exact plain
  obtain ⟨_,_,run⟩ := bind_ok run
  split at run
  · cases run
    exact List.forall_mem_singleton.mpr first
  split at run <;> cases run
  all_goals
    simp only [Declared,Group.members,List.forall_mem_cons]
    refine ⟨first,plain,?_⟩
    first | refine ⟨plain,?_⟩ | skip
    exact pair _ _ _ plain plain
theorem slices (done : lower p [] [] "" = .ok (q,ws,a,rs)) (input : Declared p.procs) : Declared q.procs := by
  simp only [lower,pure_bind] at done
  split at done
  · obtain ⟨base,bind_,done⟩ := bind_ok done
    obtain ⟨scope,empty,done⟩ := bind_ok done
    have := Except.ok.inj (show Except.ok base = .ok scope from empty)
    subst scope
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨⟨_,edits⟩,added,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨groups,run,done⟩ := bind_ok done
    have workers : Declared (groups.flatMap Group.members) := by
      intro d inside
      obtain ⟨g,mem,hit⟩ := List.mem_flatMap.mp inside
      obtain ⟨_,source,made⟩ := mapM_produced run mem
      exact group_plain made (input _ source) d hit
    have editors : Declared (edits.map Prod.fst) := by
      intro d inside
      obtain ⟨⟨v,r⟩,mem,rfl⟩ := List.mem_map.mp inside
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,selected,made⟩ := editTargets_produced added _ mem
      exact edit made (installed input bind_ _ ((ProcedureScope.bind_lexical bind_).resolves selected))
    cases done
    simp only [show "".isEmpty = true from rfl,↓reduceIte,Declared,List.forall_mem_append,List.forall_mem_cons]
    refine ⟨optionalHead _ _ _ (fun _ => rfl) ?_,workers⟩
    simp only [List.forall_mem_cons,List.forall_mem_append]
    refine ⟨(fun _ => rfl),?_,editors⟩
    split
    · simp only [List.mem_singleton,forall_eq]
      exact (fun _ => rfl)
    · simp
  · cases done
    exact input



end Callback

end ViveProofs.Typing.Producer.Protocol
