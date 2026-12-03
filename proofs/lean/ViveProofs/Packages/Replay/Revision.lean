-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Inventory

/-! A checked revision can edit, add or remove unrelated declarations.
    The plan uses the bodies of the names it read, the common records,
    literal pool, method and resident tables. -/
namespace ViveProofs.Packages.Replay
open Vive.Core

def group (p : Checked) (n : String) := p.procs.filter (·.decl.name == n)

def context (p : Checked) := {p with procs := []}

private theorem single (xs : List CheckedProc) (n : String) (keys : (xs.map (·.decl.name)).Nodup) :
    xs.filter (·.decl.name == n) = (xs.find? (·.decl.name == n)).toList := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [List.map_cons,List.nodup_cons] at keys
    by_cases named : q.decl.name = n
    · have none_ : xs.filter (·.decl.name == n) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x m hit
        exact keys.1 (List.mem_map.mpr ⟨x,m,(eq_of_beq hit).trans named.symm⟩)
      simp [named,none_]
    · simpa [named] using ih keys.2

theorem one (keys : (p.procs.map (·.decl.name)).Nodup) : group p n = (p.findProc? n).toList := by
  rw [group,Checked.findProc?_eq,single p.procs n keys]

structure Revision (p q : Checked) (reads : List String) : Prop where
  metadata : context p = context q
  reached : ∀ n ∈ reads, group p n = group q n

theorem Revision.of_lookup (left : (p.procs.map (·.decl.name)).Nodup) (right : (q.procs.map (·.decl.name)).Nodup)
    (same : context p = context q) (inputs : ∀ n ∈ reads, p.findProc? n = q.findProc? n) :
    Revision p q reads := ⟨same,fun n m => by rw [one left,one right,inputs n m]⟩

theorem Revision.symm (h : Revision p q reads) : Revision q p reads :=
  ⟨h.metadata.symm,fun n hit => (h.reached n hit).symm⟩

def retain (p : Checked) (keys : List String) : Checked :=
  {p with procs := p.procs.filter fun q => keys.contains q.decl.name}

theorem restriction (p : Checked) (sub : reads ⊆ keys) : Revision p (retain p keys) reads := by
  refine ⟨rfl,fun n hit => ?_⟩
  unfold group retain
  rw [List.filter_filter]
  congr 1
  funext d
  by_cases name : d.decl.name = n <;> simp [name,sub hit]

theorem present (hit : (retain p keys).findProc? n = some body) : n ∈ keys := by
  rw [Checked.findProc?_eq] at hit
  have name : body.decl.name = n := by simpa using List.find?_some hit
  have inside := (List.mem_filter.mp (List.mem_of_find?_eq_some hit)).2
  simpa [name] using inside

def Within (xs : List ProcInstance) (reads : List String) := ∀ i ∈ xs, i.name ∈ reads

namespace Revision
variable (h : Revision p q reads)
include h

theorem reset (xs : List CheckedProc) : {p with procs := xs} = {q with procs := xs} :=
  congrArg (fun (u : Checked) => {u with procs := xs}) h.metadata

theorem records : p.records = q.records := by
  have eq := congrArg Checked.records h.metadata
  exact eq

theorem methods : p.methods = q.methods := by
  have eq := congrArg Checked.methods h.metadata
  exact eq

theorem residents : p.residentEdits = q.residentEdits := by
  have eq := congrArg Checked.residentEdits h.metadata
  exact eq

theorem lookup (hit : n ∈ reads) : p.findProc? n = q.findProc? n := by
  simpa [group,List.head?_filter] using congrArg List.head? (h.reached _ hit)

theorem find (hit : n ∈ reads) : p.procedure n = q.procedure n := by rw [Checked.procedure,Checked.procedure,h.lookup hit]

theorem indexed (hit : n ∈ reads) : p.proceduresByName[n]? = q.proceduresByName[n]? := by
  rw [Typing.Contracts.indexed,Typing.Contracts.indexed,h.lookup hit]

theorem bound (hit : n ∈ reads) : p.proceduresByName[n]! = q.proceduresByName[n]! := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?,Std.HashMap.getElem!_eq_get!_getElem?,h.indexed hit]

theorem target (chosen : p.methods.select request = .ok dst) (inScope : dst.name ∈ reads) :
    p.selectMethod request = q.selectMethod request := by
  unfold Checked.selectMethod
  simp only [←h.methods,chosen,bind,Except.bind,Checked.checkMethodBounds,h.find inScope,h.records]

theorem select (picked : p.selectMethod req = .ok dst) (inScope : dst.name ∈ reads) : q.selectMethod req = .ok dst := by
  obtain ⟨_,hit,more⟩ := Result.bind_ok picked
  obtain ⟨_,_,done⟩ := Result.bind_ok more
  cases done
  rw [←h.target hit inScope]
  exact picked

theorem called (cover : Instances.Covers p roots all) (within : Within all reads) (source : i ∈ all)
    (site : Instances.Requested p i req) : p.selectMethod req = q.selectMethod req := by
  obtain ⟨j,picked⟩ := (cover.resolved _ source).2 req site
  have name := within j (cover.closed _ source j ⟨req,site,picked⟩)
  exact picked.trans (h.select picked name).symm

theorem search (found : p.instancesFrom roots = .ok xs) (used : Within xs reads) :
    q.instancesFrom roots = .ok xs := by
  refine Instances.transport found ?_ (fun _ dst picked mem => h.select picked (used dst mem))
  intro i m
  obtain ⟨a,recv,_⟩ := ((Instances.covers found).resolved i m).1
  have source : p.procedure i.name = .ok a := by rw [Checked.procedure,recv]; rfl
  exact ⟨a,a,source,(h.find (used i m)).symm.trans source,rfl⟩

end Revision

/-- Rewrite a traversal only where the source list demands the function. -/
theorem forIn_same {f g : α → β → Result (ForInStep β)} {xs : List α} (same : ∀ x ∈ xs, f x = g x) (start : β) :
    forIn xs start f = forIn xs start g := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at same
    simp only [List.forIn_cons,same.1,ih same.2]

theorem mapM_same {f g : α → Result β} {xs : List α} (same : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at same
    simp only [List.mapM_cons,same.1,ih same.2]

theorem choose_same {f g : α → Option β} {xs : List α} (same : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at same
    rw [List.filterMap_cons,List.filterMap_cons,same.1,ih same.2]

end ViveProofs.Packages.Replay
