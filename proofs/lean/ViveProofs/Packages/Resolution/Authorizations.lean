-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Obligations
import ViveProofs.Packages.Resolution.Views
import ViveProofs.Cost.Specialization

/-! Admission justifies an instantiated source worker in one of three
    ways. A concrete worker has no open parameters, an ordinary generic
    body receives its residual permissions from its callers, and a
    dispatch-sensitive body has its own concrete view in the safety graph. -/
namespace ViveProofs.Packages.Resolution

open Vive.Core Instances
open Cost.Specialization (ordinary)
open Requirements (Inference)

theorem ClosedInput.member (root : ClosedInput p i) : i ∈ ordinary p := by
  obtain ⟨name,args⟩ := i
  obtain ⟨rfl,q,hit,size⟩ := root
  have mono : q.decl.params = [] := by simpa using size.symm
  obtain ⟨mem,id_⟩ := findDecl?_member hit
  exact List.mem_filterMap.mpr ⟨q,mem,by simp [mono,id_]⟩

theorem ClosedInput.root (unique : (p.procs.map (·.decl.name)).Nodup) (m : i ∈ ordinary p) : ClosedInput p i := by
  obtain ⟨q,mem,h⟩ := List.mem_filterMap.mp m
  split at h <;> try contradiction
  rename_i len
  cases Option.some.inj h
  exact ⟨rfl,_,findDecl?_named unique mem,by rw [List.isEmpty_iff.mp len]; rfl⟩

theorem specialized_search (active : Admission.specializes p) :
    p.methodInstances p.needsLogicalInstances = .ok all ↔ p.instancesFrom (ordinary p) = .ok all := by
  have run : (p.methods.isEmpty && !p.needsLogicalInstances) = false := by
    cases m : p.methods with
    | nil => simpa [Admission.specializes,m,MethodTable.preparesInstances] using active
    | cons => simp
  rw [indexed_iff]
  simp only [ordinary,Checked.methodInstances,run,Bool.false_eq_true,if_false,pure_bind]
  rfl

theorem checked_instances (ok : check raw = .ok p) (active : Admission.specializes p)
    (ran : p.methodInstances p.needsLogicalInstances = .ok xs) : Requirements.checkInstances p xs = .ok () := by
  obtain ⟨unit,prepared,rfl⟩ := check_prepared ok
  unfold check withChecked withCheckedBindings at ok
  obtain ⟨_,pick,run⟩ := Result.bind_ok ok
  cases Except.ok.inj (prepared.symm.trans pick)
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  unfold Admission.specializes at active
  simp only [active,if_true,pure_bind,ran] at run
  obtain ⟨_,got,run⟩ := Result.bind_ok run
  cases Except.ok.inj got
  obtain ⟨_,done,_⟩ := Result.bind_ok run
  exact done

def SatisfiesBounds (p : Checked) (q : CheckedProc) (i : ProcInstance) :=
  Requirements.checkArguments p.records q.decl (q.decl.params.zip i.types) = .ok ()

private theorem concrete_bounds (ok : check raw = .ok p) (mem : q ∈ p.procs) (params : q.decl.params = []) :
    SatisfiesBounds p q i := by
  have valid := (check_signatures ok q mem {}).2.2.2.1
  change ∀ n ∈ q.decl.keyParams ++ q.decl.orderParams, n ∈ q.decl.params at valid
  rw [params] at valid
  have both := List.eq_nil_iff_forall_not_mem.mpr (fun n m => List.not_mem_nil (valid n m))
  obtain ⟨key,order⟩ := List.append_eq_nil_iff.mp both
  simp [SatisfiesBounds,Requirements.checkArguments,Requirements.bounds,key,order,pure,Except.pure]

private theorem selected_bounds (checked_ : Requirements.checkInstances p all = .ok ()) (m : i ∈ all)
    (known : p.findProc? i.name = some q) : SatisfiesBounds p q i := by
  have hit := (Typing.Contracts.indexed p i.name).trans known
  simp only [Requirements.checkInstances] at checked_
  obtain ⟨_,run,_⟩ := Result.bind_ok checked_
  have good : ∀ j ∈ all, SatisfiesBounds p (p.proceduresByName.get! j.name) j := by
    refine Result.each run ?_
    intro j prev ack go
    obtain ⟨_,valid,next⟩ := Result.bind_ok go
    exact ⟨⟨_,(Except.ok.inj next).symm⟩,Result.of_mapError valid⟩
  simpa [getElem!_def,hit] using good i m

inductive Backing (p : Checked) (i : ProcInstance) (q : CheckedProc) : Prop
  | concrete : q.decl.params = [] → Backing p i q
  | shared (r : Inference p scanned [] table) : Discharged r i → Backing p i q
  | numbered (r : Inference s scanned [] table) : s.records = p.records → b ∈ s.procs →
      InstanceView q b (q.decl.params.zip i.types) → Backing p i q

structure Authorized (p : Checked) (i : ProcInstance) (q : CheckedProc) : Prop where
  applied : Applied p i
  bounds : SatisfiesBounds p q i
  backing : Backing p i q

theorem authorized (ok : check raw = .ok p) (cb : CallbackTypes p) (subset_ : roots ⊆ ordinary p)
    (found : p.instancesFrom roots = .ok all) (member : i ∈ all) (known : p.findProc? i.name = some q) :
    Authorized p i q := by
  have unique := check_unique ok
  have init := fun j (m : j ∈ roots) => ClosedInput.root unique (subset_ m)
  obtain ⟨o,made⟩ := check_bodies ok
  have reached := ((instances_exact found).2 i).mp member
  have applied := reached_types made cb found (fun _ h=>(init _ h).applied) reached
  have proc := (findDecl?_member known).1
  by_cases mono : q.decl.params = []
  · exact ⟨applied,concrete_bounds ok proc mono,.concrete mono⟩
  by_cases active : Admission.specializes p
  · obtain ⟨u,s,scanned,same,step_,table,ran,_⟩ := check_requirements ok
    have rs := step_.records.trans (congrArg Checked.records same)
    obtain ⟨xs,selected,prepared⟩ := step_
    rw [same] at selected prepared
    obtain ⟨sources,hit⟩ := if_pos active ▸ prepared
    obtain ⟨ys,run,sub⟩ := Instances.subset subset_ ((specialized_search active).mp selected)
    cases Except.ok.inj (run.symm.trans found)
    have ins := sub member
    have args : i.types ≠ [] := by
      obtain ⟨_,read,len⟩ := applied.1
      cases Option.some.inj (read.symm.trans known)
      exact fun e=>mono (by simpa [e] using len.symm)
    obtain ⟨on,v,m,view_⟩ := prepared_view unique hit ins known args mono
    obtain ⟨r⟩ := (Requirements.inference_iff on).mp ran
    exact ⟨applied,selected_bounds (checked_instances ok active selected) ins known,.numbered r rs m view_⟩
  obtain ⟨_,_,r,_⟩ := check_authorized ok (Bool.eq_false_iff.mpr active) (Requirements.on_generic proc mono)
  have skip : p.methods.preparesInstances = false := by
    exact Bool.eq_false_iff.mpr (fun h => active (by simp [Admission.specializes,h]))
  have supplied := discharged r ok cb skip found (fun _ m=>(init _ m).discharged r) reached
  exact ⟨applied,supplied.declared ok known,.shared r supplied⟩

theorem from_files (src : Vive.Compiler.fromFiles files = .ok p) (inputs : roots ⊆ ordinary p)
    (run : p.instancesFrom roots = .ok all) (m : i ∈ all) (lookup : p.findProc? i.name = some q) : Authorized p i q := by
  obtain ⟨_,_,_,_,_,_,ok⟩ := (Surface.admit_iff ..).mp src
  exact authorized ok (lexical_callbacks src) inputs run m lookup

end ViveProofs.Packages.Resolution
