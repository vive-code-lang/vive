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
  leaf : d.nativeLeaf = none
  private_ : d.isPrivate = true
  method : d.isMethod = false
  callback : d.callback = none
  mode : d.foreignMode = .localCall

private def moveWorker (packageName : String) (d : Proc) :=
  if d.origin == "<mutslice>" then {d with origin := packageName ++ "/<mutslice>"} else d

/-- Intrinsic workers belong to the publishing package's own
    namespace. Resident editors retain their source position. -/
def placed (packageName : String) (d : Proc) := if packageName.isEmpty then d else moveWorker packageName d

private theorem placements (ns : String) (xs : List Proc) :
    (if ns.isEmpty then xs else xs.map fun d =>
      if d.origin == "<mutslice>" then {d with origin := ns ++ "/<mutslice>"} else d) = xs.map (placed ns) := by
  by_cases h : ns.isEmpty
  · have eq : placed ns = id := by funext d; simp [placed,h]
    simp [eq,h]
  have eq : placed ns = moveWorker ns := by funext d; simp [placed,h]
  rw [eq,if_neg h]
  rfl

theorem placed_shape (ns : String) (d : Proc) : placed ns d = {d with origin := (placed ns d).origin} := by
  unfold placed moveWorker
  split <;> first | rfl | split <;> rfl

theorem generationWith {P : Proc → Prop} (done : lower p headers interfaces ns retain = .ok (q,ws,a,rs))
    (inputs : ∀ d ∈ p.procs, P d)
    (kernel : ∀ {d}, FreshSignature d → P d)
    (edited : ∀ {base scope n src name origin target d kind v r}, ProcedureScope.bind p.procs = .ok base →
      base.addImports (headers ++ interfaces.map (·.source)) = .ok scope → scope.resolve origin target = .ok d →
      editWorker n src name d kind = .ok (v,r) → P (placed ns v))
    (grouped : ∀ {scope ids edits n pairs bound d group}, d ∈ p.procs →
      lowerProc p.records scope ids edits n pairs bound d = .ok group → ∀ q ∈ group.members, P q) :
    ∀ d ∈ q.procs, P d := by
  simp only [lower,pure_bind] at done
  split at done
  · obtain ⟨base,bind_,done⟩ := bind_ok done
    obtain ⟨scope,linked,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨⟨_,edits⟩,added,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨groups,run,done⟩ := bind_ok done
    have workers : ∀ d ∈ groups.flatMap Group.members, P d := by
      intro d inside
      obtain ⟨g,mem,hit⟩ := List.mem_flatMap.mp inside
      obtain ⟨_,source,made⟩ := mapM_produced run mem
      exact grouped source made d hit
    have editors : ∀ d ∈ edits.map Prod.fst, P (placed ns d) := by
      intro d inside
      obtain ⟨⟨v,r⟩,mem,rfl⟩ := List.mem_map.mp inside
      obtain ⟨_,_,_,_,_,selected,made⟩ := editTargets_produced added _ mem
      obtain ⟨_,selected⟩ := ProcedureScope.resolveCall_origin selected
      exact edited bind_ linked selected made
    have builtin {d} (h : FreshSignature d) : P (placed ns d) := by
      rw [placed_shape]
      apply kernel
      cases h; constructor <;> assumption
    cases done
    simp only [List.forall_mem_append,List.forall_mem_cons]
    refine ⟨optionalHead _ _ _ (kernel (by constructor <;> rfl)) ?_,workers⟩
    rw [placements,List.forall_mem_map]
    simp only [List.forall_mem_cons,List.forall_mem_append]
    refine ⟨builtin (by constructor <;> rfl),?_,editors⟩
    split
    · simp only [List.mem_singleton,forall_eq]
      exact builtin (by constructor <;> rfl)
    · simp
  · cases done
    exact inputs

theorem generation {P : Proc → Prop} (done : lower p [] [] "" = .ok (q,ws,a,rs))
    (inputs : ∀ d ∈ p.procs, P d)
    (kernel : ∀ {d}, FreshSignature d → P d)
    (edited : ∀ {scope n src name d kind v r}, ProcedureScope.bind p.procs = .ok scope → d ∈ scope.procs →
      editWorker n src name d kind = .ok (v,r) → P v)
    (grouped : ∀ {scope ids edits n pairs bound d group}, d ∈ p.procs →
      lowerProc p.records scope ids edits n pairs bound d = .ok group → ∀ q ∈ group.members, P q) :
    ∀ d ∈ q.procs, P d := by
  refine generationWith done inputs kernel ?_ grouped
  intro base scope n src name origin target d kind v r bound extended found made
  cases Except.ok.inj (show Except.ok base = .ok scope from extended)
  exact edited bound ((ProcedureScope.bind_lexical bound).resolves found) made

end Vive.Core.ExclusiveSlices
