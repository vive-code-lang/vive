-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Specialization.Inventory
import Vive.Core.Check.Growth
import ViveProofs.Surface.Files

/-! Growth admission and resolution of needed calls suffice for finite
    native specialization. Source admission resolves all instances
    reachable from the nongeneric declarations. -/
namespace ViveProofs.Cost.Specialization

open Vive.Core Vive.Core.TypeGrowth Vive.Analysis.Reachable
open ViveProofs.Packages.Instances (Needed Resolved Covers indexed_iff)

def Ready (p : Checked) (roots : List ProcInstance) := ∀ i, Needed p roots i → Resolved p i

theorem ready_of {p : Checked} (ran : p.instancesFrom roots = .ok xs) : Ready p roots := by
  have facts := Packages.Instances.covers ran
  exact fun i h => facts.resolved i (facts.needed h)

def Bounded (p : Checked) (roots xs : List ProcInstance) :=
  ∃ run : reachableFromRoots roots p.methodCallees = .ok xs, Counted (inventory p roots) run

def Discovered (p : Checked) (roots xs : List ProcInstance) := p.instancesFrom roots = .ok xs ∧ Bounded p roots xs

theorem bounded_methods {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ())
    (ran : p.instancesFrom roots = .ok xs) : Discovered p roots xs := by
  have run := indexed_iff.mp ran
  refine ⟨ran,run,accounted keys growth run (fun i m => ((Packages.Instances.instances_exact ran).2 i).mp m) ?_⟩
  intro i m
  obtain ⟨cs,got,_⟩ := (reachableFromRoots_exact run).2.2 i m
  simp only [Worklist.degree,got,Except.toOption,Option.getD_some,branching got,Nat.le_refl]

/-- Even when one call fails, all individually resolved paths fit in
    the finite population determined by the parameter origins. -/
theorem finite_needed {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ()) :
    ∃ xs : List ProcInstance, ∀ i, i ∈ xs ↔ Needed p roots i := by
  classical
  let selectable := (candidates p roots (nativeGraph p)).filter (fun x => decide (Needed p roots x))
  have iff_ (i) : i ∈ selectable ↔ Needed p roots i := by
    simp only [selectable,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨member_of keys growth h,h⟩⟩
  exact ⟨_,iff_⟩

/-- Finiteness follows from the growth check. The outstanding obligations
    are exactly the availability and resolution of each needed invocation. -/
theorem discovery_iff {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ()) :
    (∃ xs, Discovered p roots xs) ↔ Ready p roots := by
  constructor
  · exact fun ⟨_,run,_⟩ => ready_of run
  intro ready
  obtain ⟨selectable,iff_⟩ := finite_needed (roots := roots) keys growth
  have cover : Covers p roots selectable :=
    ⟨fun i m => (iff_ i).mpr (.root m),fun i m => ready i ((iff_ i).mp m),
      fun i m j edge => (iff_ j).mpr (.call ((iff_ i).mp m) edge)⟩
  obtain ⟨xs,ran⟩ := Packages.Instances.admits.mpr ⟨_,cover⟩
  exact ⟨xs,bounded_methods keys growth ran⟩

theorem checked_iff {p : Checked} (ok : Vive.Core.check program = .ok p) :
    (∃ xs, Discovered p roots xs) ↔ Ready p roots := discovery_iff (source_keys ok) (check_growth ok)

def Named (p : Checked) (roots : List ProcInstance) := ∀ x ∈ roots, ∃ q, p.findProc? x.name = some q

private theorem plain_select {p : Checked} (plain : p.methods = []) (i) : p.selectMethod i = .ok i := by
  simp [Checked.selectMethod,MethodTable.select,Checked.checkMethodBounds,plain,bind,Except.bind,pure,Except.pure]

private theorem plain_ready {p : Checked} (plain : p.methods = []) (checked_ : finiteNativeInstantiations p = .ok ())
    (init : Named p roots) : Ready p roots := by
  have all := collected (extracted checked_).1
  intro i wanted
  have known : ∃ q, p.findProc? i.name = some q := by
    cases wanted with
    | root m => exact init _ m
    | call _ edge =>
      obtain ⟨r,⟨q,found,n,ts,invoked,rfl⟩,sel⟩ := edge
      obtain ⟨cs,read_,spec⟩ := all q (owner found).1
      obtain ⟨dst,who,_⟩ := spec _ ((CheckedProc.callSites_iff read_).mpr invoked) _ List.mem_cons_self
      rw [plain_select plain] at sel
      cases Except.ok.inj sel
      exact ⟨dst,who⟩
  obtain ⟨q,read_⟩ := known
  obtain ⟨_,calls,_⟩ := all q (owner read_).1
  exact ⟨⟨q,read_,(CheckedProc.callSites_ok_iff q).mp (by rw [calls]; rfl)⟩,fun r _ => ⟨r,plain_select plain r⟩⟩

/-- With ordinary calls, any roots whose procedure names exist may
    start the search, including roots with generic type arguments. -/
theorem instances {p : Checked} (plain : p.methods = []) (ok : finiteNativeInstantiations p = .ok ())
    (init : Named p roots) : ∃ xs, p.instancesFrom roots = .ok xs ∧ Bounded p roots xs := by
  have keys : GroundKeys p.methods := by
    intro n item h
    cases item <;> simp [Packages.Resolution.Stored,Packages.Resolution.get,plain] at h
  exact (discovery_iff keys ok).mpr (plain_ready plain ok init)

theorem entry {p : Checked} (plain : p.methods = []) (ok : finiteNativeInstantiations p = .ok ())
    (known : p.findProc? name = some q) :
    ∃ xs, p.reachableInstances name = .ok xs ∧ Bounded p [⟨name,[]⟩] xs :=
  instances plain ok (fun _ m => by cases List.mem_singleton.mp m; exact ⟨q,known⟩)

abbrev ordinary := Checked.ordinaryRoots

theorem named (p : Checked) : Named p (ordinary p) := by
  intro i mem
  obtain ⟨q,h,eq⟩ := List.mem_filterMap.mp mem
  split at eq <;> try contradiction
  cases Option.some.inj eq
  simp only [Checked.findProc?_eq,←Option.isSome_iff_exists,List.find?_isSome]
  exact ⟨q,h,by simp⟩

theorem roots_named (p : Checked) : Named p p.methodRoots := by
  intro i h
  rcases List.mem_append.mp h with m | m
  · exact named p i m
  have found := (List.mem_filter.mp m).2
  change (p.findProc? i.name).any _ = true at found
  cases h : p.findProc? i.name with
  | none => rw [h] at found; contradiction
  | some q => exact ⟨q,rfl⟩

theorem ordinary_search {p : Checked} (plain : p.methods = []) (ok : finiteNativeInstantiations p = .ok ()) :
    ∃ xs, p.methodInstances true = .ok xs ∧ Bounded p p.methodRoots xs := by
  obtain ⟨xs,found,h⟩ := instances plain ok (roots_named p)
  have run := indexed_iff.mp found
  refine ⟨xs,?_,h⟩
  simpa [Checked.methodInstances,plain] using run

/-- The source checker discharges the procedure growth premise. -/
theorem checked (ok : Vive.Core.check program = .ok p) (plain : p.methods = []) (init : Named p roots) :
    ∃ xs, p.instancesFrom roots = .ok xs ∧ Bounded p roots xs :=
  instances plain (check_growth ok) init

theorem full {p : Checked} (growth : finiteNativeInstantiations p = .ok ())
    (checked_ : ∃ xs, p.methodInstances p.needsLogicalInstances = .ok xs) :
    ∃ xs, p.instancesFrom (ordinary p) = .ok xs := by
  by_cases plain : p.methods = []
  · obtain ⟨xs,run,_⟩ := instances plain growth (named p)
    exact ⟨xs,run⟩
  obtain ⟨xs,ran⟩ := checked_
  have active : p.methods.isEmpty = false := by simpa
  have run : p.instancesFrom p.methodRoots = .ok xs := indexed_iff.mpr (by
    simpa [Checked.methodInstances,active] using ran)
  obtain ⟨ys,selected,_⟩ := Packages.Instances.subset p.ordinary_subset run
  exact ⟨ys,selected⟩

theorem selects {p : Checked} (growth : finiteNativeInstantiations p = .ok ()) (keys : GroundKeys p.methods)
    (checked_ : ∃ xs, p.methodInstances p.needsLogicalInstances = .ok xs) (subset : roots ⊆ ordinary p) :
    ∃ xs, Discovered p roots xs := by
  obtain ⟨_,all⟩ := full growth checked_
  obtain ⟨xs,run,_⟩ := Packages.Instances.subset subset all
  exact ⟨xs,bounded_methods keys growth run⟩

/-- Any list of nongeneric roots may share and recursively select
    derived instances, including exact, receiver and family targets. -/
theorem source {p : Checked} (ok : Vive.Core.check program = .ok p) (subset : roots ⊆ ordinary p) :
    ∃ xs, Discovered p roots xs :=
  selects (check_growth ok) (source_keys ok) (check_methods ok) subset

theorem recheck {image : KeyLower.ConcreteImage} (ok : image.recheck = .ok p) (subset : roots ⊆ ordinary p) :
    ∃ xs, Discovered p roots xs :=
  selects (image.recheck_growth ok) (rechecked_keys ok) (image.recheck_methods ok) subset

theorem concrete_entry (ok : Vive.Core.check program = .ok p) (declared : q ∈ p.procs) (no_params : q.decl.params = []) :
    ∃ xs, p.reachableInstances q.decl.name = .ok xs ∧ Bounded p [⟨q.decl.name,[]⟩] xs :=
  source ok (fun _ m => by
    cases List.mem_singleton.mp m
    exact List.mem_filterMap.mpr ⟨q,declared,by simp [no_params]⟩)

theorem files (ok : Vive.Compiler.fromFiles snapshot configure = .ok p) (subset : roots ⊆ ordinary p) :
    ∃ xs, Discovered p roots xs := by
  obtain ⟨_,_,_,_,_,_,done⟩ := (Surface.admit_iff ..).mp ok
  exact source done subset

end ViveProofs.Cost.Specialization
