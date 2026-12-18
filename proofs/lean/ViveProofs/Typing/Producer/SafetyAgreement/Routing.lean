-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.SafetyAgreement
import ViveProofs.Packages.Instances.Dispatch

/-! Monomorphic workers in a reused graph retain their names through safety preparation. The active tuple policy visits every such worker when it computes instance-specific decisions. -/
namespace ViveProofs.Typing.Producer.SafetyAgreement

open Vive.Core Vive.Core.Typing Admission KeyLower Packages

abbrev mono (name : String) : ProcInstance := ⟨name,[]⟩

def workers (g : Checked) := g.procs.map (fun q => mono q.decl.name)

theorem worker (mem : q ∈ g.procs) : mono q.decl.name ∈ workers g := List.mem_map_of_mem mem

def Selects (g s : Checked) := ∀ q ∈ g.procs, ∀ n, q.Invokes n [] → s.selectMethod (mono n) = .ok (mono n)

structure Routes (g s : Checked) (supplied_ : List ProcInstance) : Prop where
  supply : (supplied_ = [] ∧ s.methods = []) ∨ workers g ⊆ supplied_
  selects : Selects g s
  unique : s.methods.Unique

private theorem choose {p s : Checked} (same : s.methods = p.methods)
    (old : p.selectMethod (mono n) = .ok (mono n)) : s.selectMethod (mono n) = .ok (mono n) := by
  have method_ := Resolution.requested old
  rw [Checked.selectMethod,same,method_]; simp [bind,Except.bind,Checked.checkMethodBounds,pure,Except.pure]

private theorem discovered {p : Checked} (src : Vive.Core.check raw = .ok p) (keep : sourceGraph? p all = .ok (some g))
    (read : p.methodInstances mode = .ok xs) : Routes g p xs := by
  have unique := check_methodNames src
  unfold Checked.methodInstances at read
  split at read
  · rename_i off
    have e : p.methods = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp off).1
    refine ⟨.inl ⟨(Except.ok.inj read).symm,e⟩,?_,unique⟩
    intro q m n _
    simp [Checked.selectMethod,Checked.checkMethodBounds,MethodTable.select,e,pure,Except.pure,bind,Except.bind]
  simp only [pure_bind] at read
  have full := Instances.covers (Instances.indexed_iff.mpr read)
  have provided (q : CheckedProc) (m : q ∈ g.procs) : mono q.decl.name ∈ xs := by
    apply full.roots
    apply p.ordinary_subset
    obtain ⟨old,reuse⟩ := (sourceGraph_workers keep).2.2 _ m
    exact List.mem_filterMap.mpr ⟨q,old,by simp [reusable_parameters reuse,mono]⟩
  refine ⟨.inr ?_,?_,unique⟩
  · intro i h
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp h
    exact provided q m
  intro q m n uses
  obtain ⟨selected,hit⟩ := (full.resolved _ (provided q m)).2 (mono n)
    ⟨q,(WorkerLookup.reused keep).2 _ m,n,[],uses,rfl⟩
  rwa [Resolution.concrete src _ _ hit] at hit

private theorem prepared {p s : Checked} (in_ : Routes g p xs)
    (made : AdmissionInstances.prepare p xs rows = .ok (s,supplied_,other)) : Routes g s supplied_ := by
  unfold AdmissionInstances.prepare at made
  dsimp only at made
  split at made
  · cases made
    exact in_
  simp only [pure_bind] at made
  obtain ⟨add,_,done⟩ := Result.bind_ok made
  cases e : add.unzip
  rw [e] at done
  cases done
  refine ⟨?_,fun q m n use_ => choose ?_ (in_.selects q m n use_),in_.unique⟩
  · rcases in_.supply with ⟨rfl,no⟩|ok
    · exact .inl ⟨rfl,no⟩
    right
    intro i m
    apply List.mem_map.mpr
    refine ⟨i,ok m,?_⟩
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    change ((AdmissionInstances.Aliases.index (AdmissionInstances.nameInstances p xs)).lookup (mono q.decl.name)).elim _ _ = _
    simp [Option.orElse,AdmissionInstances.Aliases.index,Vive.Analysis.Associations.ofList,mono,no_name]
  rfl

theorem routes {unit : Admission.Prepared} (src : Vive.Core.check raw = .ok unit.checked)
    (stage : Admission.Safety unit s supplied_) (keep : sourceGraph? unit.checked all = .ok (some g)) :
    Routes g s supplied_ := by
  obtain ⟨_,read,done⟩ := stage
  have initial := discovered src keep read
  split at done
  · obtain ⟨_,made⟩ := done
    exact prepared initial made
  rw [done.1,done.2]
  exact initial

theorem callback {p g : Checked} (keep : sourceGraph? p all = .ok (some g)) (m : q ∈ g.procs)
    (hit : q.decl.callback = some (n,ts)) : ts = [] := by
  have ok := ((sourceGraph_workers keep).2.2 _ m).2
  simp only [reusableBody,Bool.and_eq_true,hit,Option.all_some,List.isEmpty_iff] at ok
  exact ok.1.1.1.2

end ViveProofs.Typing.Producer.SafetyAgreement
