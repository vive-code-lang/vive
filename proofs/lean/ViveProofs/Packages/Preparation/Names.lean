-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Inventory
import ViveProofs.Packages.Resolution.Winner
import ViveProofs.Typing.Producer.Images
import ViveProofs.Typing.Producer.Headers
import ViveProofs.Typing.Producer.CallArity

/-! A native search enumerates distinct pairs of names and type tuples.
    After concrete rechecking every call and declared callback carries
    the empty tuple, so the enumeration also has distinct names. -/
namespace ViveProofs.Packages.Preparation
open Vive.Core Instances KeyLower
open ViveProofs.Typing.Producer

private def ConcreteCalls (p : Checked) :=
  ∀ q ∈ p.procs, ∀ n ts, q.Invokes n ts → ts = []

private theorem choice {p : Checked} (hit : p.selectMethod (concrete n) = .ok i) : i.types = [] := by
  rcases Resolution.chosen (Resolution.requested hit) with rfl | ⟨_,_,pick⟩
  · rfl
  cases pick
  rfl

private theorem needed {rs : List String} (h : ConcreteCalls p) (visit : Needed p (rs.map concrete) i) : i.types = [] := by
  cases visit with
  | root m => obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
  | call _ site =>
    obtain ⟨_,⟨q,read,n,ts,call,rfl⟩,selected⟩ := site
    have mem := procedure_member (procedure_iff.mpr read)
    rw [h q mem n ts call] at selected
    exact choice selected

private theorem names_of_concrete {is_ : List ProcInstance} (h : is_.Nodup) (mono : ∀ i ∈ is_, i.types = []) :
    (is_.map ProcInstance.name).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (p := h)
  intro i j hi hj diff same
  have ti := mono i hi
  have tj := mono j hj
  cases i; cases j
  cases ti; cases tj; cases same
  exact diff rfl

private theorem reused_names (h : sourceGraph? p all = .ok (some g)) (distinct : all.Nodup) :
    (g.procs.map (·.decl.name)).Nodup := by
  obtain ⟨_,mapped,empty,_⟩ := sourceGraphWith_results h
  rw [(Retained.read mapped).names]
  exact names_of_concrete distinct empty

private theorem pruned_names {img : ConcreteImage} (h : img.prune checked entry others = .ok g)
    (mono : ConcreteCalls checked) : (g.procs.map (·.decl.name)).Nodup := by
  obtain ⟨is_,selected,rest⟩ := Result.bind_ok h
  obtain ⟨bodies,read,done⟩ := Result.bind_ok rest
  let rs := entry :: others.filterMap fun n => img.named.lookup (concrete n)
  have visit : checked.instancesFrom (rs.map concrete) = .ok is_ := by
    simpa [rs,List.map_filterMap,concrete] using selected
  obtain ⟨distinct,iff_⟩ := instances_exact visit
  have names := names_of_concrete distinct fun i m => needed mono ((iff_ i).mp m)
  rw [←(Retained.read read).names] at names
  cases done
  dsimp only
  split
  · exact names
  rw [List.map_map]
  apply Eq.mpr _ names
  apply congrArg List.Nodup
  apply List.map_congr_left
  intro q _
  dsimp only [Function.comp_apply]
  split <;> rfl

private theorem rechecked_calls (lib : Templates.Library)
    (built : ConcreteImage.build p root all wanted imageLayout = .ok img) (ok : img.recheck = .ok g) : ConcreteCalls g := by
  have headers := Images.built_headers built (.inr lib)
  have mono (t : CheckedProc) (mem : t ∈ g.procs) : t.decl.params = [] := img.recheck_parameters headers ok mem
  obtain ⟨_,made⟩ := img.recheck_bodies ok
  rintro q member n ts (⟨_,_,_,_,_,_,_,body⟩|⟨_,cb⟩)
  · obtain ⟨t,hit,len,_⟩ := produced_arity made member body
    simpa [mono t (procedure_member (procedure_iff.mpr hit))] using len
  obtain ⟨target,read,len⟩ := produced_callback (plan := {}) (cb := (n,ts)) made member (by simp [cb])
  obtain ⟨callee,hit,rfl⟩ := Option.map_eq_some'.mp read
  simpa [mono _ (procedure_member (procedure_iff.mpr hit))] using len

/-- Every retained declaration occurs at a unique symbol in the final
    graph for a batch of roots, including the generated key workers. -/
theorem selected_names (library : Templates.Library) {p : Checked}
    (run : p.specializeRoots roots imageLayout = .ok (g,named)) : (g.procs.map (·.decl.name)).Nodup := by
  cases roots with
  | nil => cases run; simp
  | cons root rs =>
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    obtain ⟨all,chosen,run⟩ := Result.bind_ok run
    obtain ⟨source,keep,run⟩ := Result.bind_ok run
    cases source with
    | some graph => cases run; exact reused_names keep (instances_exact chosen).1
    | none =>
      rcases lowerInstances_prune run with ⟨bad,_⟩|⟨_,_,_,_,made,read,_,prune⟩
      · contradiction
      have calls := rechecked_calls library made read
      exact pruned_names prune calls

/-- The public reference runner forces specialization even when
    the original graph is reusable. Its pruned names are unique. -/
theorem lowered_names (library : Templates.Library) (run : lowerKeys p root = .ok g) :
    (g.procs.map (·.decl.name)).Nodup := by
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,made,run⟩ := Result.bind_ok run
  cases run
  rcases lowerInstances_prune made with ⟨bad,_⟩|⟨_,_,_,_,built,read,_,prune⟩
  · contradiction
  have calls := rechecked_calls library built read
  exact pruned_names prune calls

theorem prepared_names (library : Templates.Library) {p : Checked}
    (run : p.prepareRoots root = .ok (g,named)) : (g.procs.map (·.decl.name)).Nodup := by
  rw [Surface.RootSelection.cached_eq] at run
  exact selected_names library ((Surface.RootSelection.singleton_iff p root).mpr run)

end ViveProofs.Packages.Preparation
