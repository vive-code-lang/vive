-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Source
import Vive.Core.Requirements.Closure

/-! Every selected join contributes a child trampoline. The debug
    renderer may annotate its lines with source directives. -/
namespace ViveProofs.Protocols.Native

open Vive.Core Native
open Diagnostics.Debug.Definition (Includes joined)

private theorem nonempty {xs : List α} (member : x ∈ xs) : xs.isEmpty = false := by
  cases xs
  · contradiction
  · rfl

theorem worker_child {w : WorkerPlan} {plan : SelectedWorkers} (member : w ∈ plan.workers)
    (ordinary : w.proc.decl.nativeLeaf = none) (gate : pc ∈ Parallel.gates w.proc)
    (made : WorkerBody.render plan root scans wrappers = .ok outputs) :
    ∃ site code text, Parallel.site w.proc pc = .ok site ∧ w.toEmitter.joinTrampoline site = .ok code ∧
      text ∈ outputs ∧ Includes (w.toEmitter.sourceHelper code (some site.gate)) text := by
  rcases plan with ⟨read_,workers⟩
  unfold WorkerBody.render at made
  obtain ⟨tables,_,made⟩ := Result.bind_ok made
  obtain ⟨defs,emitted,made⟩ := Result.bind_ok made
  obtain ⟨_,_,made⟩ := Result.bind_ok made
  cases Except.ok.inj made
  have selected : ∃ sig, (w,sig) ∈ workerPrototypes workers root := ⟨_,List.mem_map.mpr ⟨w,member,rfl⟩⟩
  obtain ⟨_,used⟩ := selected
  obtain ⟨text,part,run⟩ := Requirements.mapM_member emitted (List.mem_append_left [] used)
  obtain ⟨sites,placed,run⟩ := Result.bind_ok run
  obtain ⟨site,here,found⟩ := Requirements.mapM_member placed gate
  obtain ⟨body,_,run⟩ := Result.bind_ok run
  simp only [ordinary,nonempty here,Option.isSome_none,Bool.false_eq_true,ite_false,pure_bind] at run
  split at run
  all_goals
    obtain ⟨helpers,checked,stored⟩ := Result.bind_ok run
    obtain ⟨helper,inside,built⟩ := Requirements.mapM_member checked here
    obtain ⟨code,issued,done⟩ := Result.bind_ok built
    cases Except.ok.inj done
    refine ⟨site,code,text,found,issued,by simp [part],?_⟩
    rw [← Except.ok.inj stored]
    exact joined (List.mem_append_left _ inside) _

/-- A gate in a selected worker contributes the mask plan for its actual
    right child. Its terminating trampoline has no restoration point. -/
theorem emitted_child {w : WorkerPlan} {l : Lowering} {tables : PreparedTables} (unit : Vive.C.TranslationUnit)
    (made : l.definitions root tables prepared wrappers = .ok unit.definitions)
    (member : w ∈ (l.planWorkers (tables.words l.graph) prepared).workers)
    (ordinary : w.proc.decl.nativeLeaf = none) (gate : pc ∈ Parallel.gates w.proc) :
    ∃ site intro_ args, Parallel.site w.proc pc = .ok site ∧
      let body := trampoline w.frames.channel (w.toEmitter.forkCall site true "frame->pair" args)
      let code := intro_ ++ Mask.render (Mask.child body) ++ "\n}"
      w.toEmitter.joinTrampoline site = .ok code ∧
        Includes (w.toEmitter.sourceHelper code (some site.gate)) unit.render ∧
        ∀ {ops}, ops <+: Mask.child body → Masked (run h (initial prior pending) ops).visits := by
  obtain ⟨site,code,text,found,issued,hit,inside⟩ := worker_child member ordinary gate made
  obtain ⟨begin_,args,eq⟩ := child_issued issued
  subst code
  exact ⟨site,begin_,args,found,issued,inside.trans (definition_in_unit unit hit),
    fun pre => (child_masked h prior pending _).prefix pre⟩

end ViveProofs.Protocols.Native
