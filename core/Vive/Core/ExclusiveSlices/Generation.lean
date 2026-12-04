-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Parameters
import Vive.Core.SourceScope.Visibility

/-! A predicate on the direct kernels, edit workers and lowered groups holds for every member of a fresh slice expansion. -/
namespace Vive.Core.ExclusiveSlices
open Result

/-- A signature constructed with fresh slots and ordinary bindings. -/
structure FreshSignature (d : Proc) : Prop where
  values : d.valueInputs = []
  staged : d.stagedResults = []
  args : d.args.all (·.placeHome.isNone)
  locals : d.locals.all (·.placeHome.isNone)
  mapped : d.byteMap = none

theorem generation {P : Proc → Prop} (done : lower p [] [] "" = .ok (q,ws,a,rs))
    (inputs : ∀ d ∈ p.procs, P d)
    (kernel : ∀ {d}, FreshSignature d → P d)
    (edited : ∀ {scope n src name d kind v r}, ProcedureScope.bind p.procs = .ok scope → d ∈ scope.procs →
      editWorker n src name d kind = .ok (v,r) → P v)
    (grouped : ∀ {scope ids edits n pairs bound d group}, d ∈ p.procs →
      lowerProc p.records scope ids edits n pairs bound d = .ok group → ∀ q ∈ group.members, P q) :
    ∀ d ∈ q.procs, P d := by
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
    have workers : ∀ d ∈ groups.flatMap Group.members, P d := by
      intro d inside
      obtain ⟨g,mem,hit⟩ := List.mem_flatMap.mp inside
      obtain ⟨_,source,made⟩ := mapM_produced run mem
      exact grouped source made d hit
    have editors : ∀ d ∈ edits.map Prod.fst, P d := by
      intro d inside
      obtain ⟨⟨v,r⟩,mem,rfl⟩ := List.mem_map.mp inside
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,selected,made⟩ := editTargets_produced added _ mem
      exact edited bind_ ((ProcedureScope.bind_lexical bind_).resolves selected) made
    cases done
    simp only [show "".isEmpty = true from rfl,↓reduceIte,List.forall_mem_append,List.forall_mem_cons]
    refine ⟨optionalHead _ _ _ (kernel ⟨rfl,rfl,rfl,rfl,rfl⟩) ?_,workers⟩
    simp only [List.forall_mem_cons,List.forall_mem_append]
    refine ⟨kernel ⟨rfl,rfl,rfl,rfl,rfl⟩,?_,editors⟩
    split
    · simp only [List.mem_singleton,forall_eq]
      exact kernel ⟨rfl,rfl,rfl,rfl,rfl⟩
    · simp
  · cases done
    exact inputs

end Vive.Core.ExclusiveSlices
