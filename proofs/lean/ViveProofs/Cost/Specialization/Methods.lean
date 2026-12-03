-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Specialization
import ViveProofs.Cost.Specialization.Dispatch
import ViveProofs.Surface.Files

/-! Growth admission and resolution of needed calls suffice to obtain
    a finite specialization. Source admission resolves all instances
    reachable from the nongeneric declarations. Distinct requested
    sites share parameter assignments before dispatching a target. -/
namespace ViveProofs.Cost.Specialization

open Vive.Core Vive.Core.TypeGrowth
open ViveProofs.Packages.Instances (Needed Resolved Covers)

def dispatched (p : Checked) (roots : List ProcInstance) : Inventory :=
  { base := vocabulary (seeds roots)
    forms := vocabulary (((sites p).flatMap (recipes p)).flatMap Prod.snd)
    edges := nativeGraph p }

theorem includes (site : c ∈ sites p) (choice : option_ ∈ recipes p c) :
    option_.2 ⊆ (dispatched p roots).forms :=
  fun _ h => original _ (List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr ⟨_,site,choice⟩,h⟩)

theorem Inventory.projection {v : Inventory} {p : Checked} {q dst : CheckedProc} {i j : ProcInstance}
    (base_ : Subclosed v.base) (forms_ : Subclosed v.forms) (growth : Vive.Core.TypeGrowth.check v.edges = .ok ())
    (fit : v.Holds i q) (forms : ts ⊆ v.forms) (arcs : Supplies v.edges i.name j.name dst.decl.params ts)
    (project_ : Projection (q.decl.params.zip i.types) ts j.types) (found : p.findProc? j.name = some dst) :
    v.Admits p j := by
  have width : depths ts ≤ depths v.forms := depths_le.mpr fun _ h => depths_le.mp (Nat.le_refl _) _ (forms h)
  have holds_ (t n) (h : (t,n) ∈ ts.zip dst.decl.params) : Constrained (stage v.edges) i.name j.name n t :=
    fun _ _ m => stage_supports growth (arcs (emits h m))
  have total := site_height (stage_le _) fit.2 width
  refine ⟨Nat.le_trans project_.size total,_,found,?_,?_⟩
  · intro n t read_
    obtain ⟨x,slot,part⟩ := project_.position read_
    have root_ := allowed fit.1 (forms (List.of_mem_zip slot).1) (holds_ _ _ slot)
    exact pool_closed base_ forms_ _ _ root_ part
  intro n
  rw [Ty.subst]
  cases read_ : (dst.decl.params.zip j.types).lookup n
  · simp [depth]
  obtain ⟨x,slot,part⟩ := project_.position read_
  have top := argument _ _ fit.2 (depths_le.mp width _ (List.of_mem_zip slot).1) (holds_ _ _ slot)
  exact Nat.le_trans (sub_depth part) top

theorem assigned {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ())
    (source : (dispatched p roots).Admits p x) (edge : Packages.Instances.Edge p x y)
    (callee : p.findProc? y.name = some dest) :
    y ∈ (dispatched p roots).candidates p ∧ (dispatched p roots).Admits p y := by
  let v := dispatched p roots
  obtain ⟨raw,accepted⟩ := extracted growth
  obtain ⟨r,⟨q,hit,n,ts,invoked,rfl⟩,selected⟩ := edge
  obtain ⟨_,q',read_,fit⟩ := source
  cases Option.some.inj (read_.symm.trans hit)
  obtain ⟨m,caller⟩ := owner hit
  obtain ⟨cs,sites_,all⟩ := collected raw _ m
  have site := (CheckedProc.callSites_iff sites_).mpr invoked
  have known := listed m sites_ site
  have recipe := Inventory.candidate fit known (includes known List.mem_cons_self)
  have requested_ := Packages.Resolution.requested selected
  constructor
  · simpa only [Inventory.target,requested_,Except.toOption,Option.getD_some] using recipe
  rcases describes keys selected with empty | ⟨c,choice,named_,part⟩
  · exact Inventory.root (by rw [empty]; simp) callee
  obtain ⟨_,target,arcs⟩ := all _ site _ choice
  rw [named_] at target
  cases Option.some.inj (target.symm.trans callee)
  rw [named_,caller] at arcs
  exact Inventory.projection (v := v) (vocabulary_closed _) (vocabulary_closed _) accepted fit (includes known choice)
    arcs part callee

def Ready (p : Checked) (roots : List ProcInstance) := ∀ i, Needed p roots i → Resolved p i

theorem ready_of {p : Checked} (ran : p.instancesFrom roots = .ok xs) : Ready p roots := by
  have facts := Packages.Instances.covers ran
  exact fun i h => facts.resolved i (facts.needed h)

/-- Every needed context is in the bounded population. Each redirect
    uses the slot ranks of its selected worker. -/
theorem member_of {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ())
    (ready : Ready p roots) (wanted : Needed p roots i) :
    let v := dispatched p roots
    i ∈ roots ++ v.candidates p ∧ v.Admits p i := by
  induction wanted with
  | root h =>
    obtain ⟨q,found,_⟩ := (ready _ (.root h)).1
    exact ⟨List.mem_append_left _ h,Inventory.root (fun _ m => original _ (List.mem_flatMap.mpr ⟨_,h,m⟩)) found⟩
  | call parent edge ih =>
    obtain ⟨q,found,_⟩ := (ready _ (.call parent edge)).1
    obtain ⟨m,admit⟩ := assigned keys growth ih.2 edge found
    exact ⟨List.mem_append_right _ m,admit⟩

def Discovered (p : Checked) (roots xs : List ProcInstance) :=
  p.instancesFrom roots = .ok xs ∧ Budget (dispatched p roots) p roots xs

theorem bounded_methods {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ())
    (ran : p.instancesFrom roots = .ok xs) : Discovered p roots xs := by
  refine ⟨ran,accounted (indexed_iff.mp ran) (fun i h => ?_)⟩
  exact member_of keys growth (ready_of ran) (((Packages.Instances.instances_exact ran).2 i).mp h)

/-- Finiteness follows from the growth check. The outstanding obligations
    are exactly the availability and resolution of each needed invocation. -/
theorem discovery_iff {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ()) :
    (∃ xs, Discovered p roots xs) ↔ Ready p roots := by
  constructor
  · exact fun ⟨_,run,_⟩ => ready_of run
  intro ready
  classical
  let v := dispatched p roots
  let selectable := (roots ++ v.candidates p).filter (fun x => decide (Needed p roots x))
  have iff_ (i) : i ∈ selectable ↔ Needed p roots i := by
    simp only [selectable,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨(member_of keys growth ready h).1,h⟩⟩
  have cover : Covers p roots selectable :=
    ⟨fun i m => (iff_ i).mpr (.root m),fun i m => ready i ((iff_ i).mp m),
      fun i m j edge => (iff_ j).mpr (.call ((iff_ i).mp m) edge)⟩
  obtain ⟨xs,ran⟩ := Packages.Instances.admits.mpr ⟨_,cover⟩
  exact ⟨xs,bounded_methods keys growth ran⟩

theorem checked_iff {p : Checked} (ok : Vive.Core.check program = .ok p) :
    (∃ xs, Discovered p roots xs) ↔ Ready p roots := discovery_iff (source_keys ok) (check_growth ok)

theorem full {p : Checked} (growth : finiteNativeInstantiations p = .ok ())
    (checked_ : ∃ xs, p.methodInstances p.needsLogicalInstances = .ok xs) :
    ∃ xs, p.instancesFrom (ordinary p) = .ok xs := by
  by_cases plain : p.methods = []
  · obtain ⟨xs,run,_⟩ := instances plain growth (named p)
    exact ⟨xs,run⟩
  obtain ⟨xs,ran⟩ := checked_
  have active : p.methods.isEmpty = false := by simpa
  refine ⟨xs,indexed_iff.mpr ?_⟩
  simpa [Checked.methodInstances,active,ordinary] using ran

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
    ∃ xs, p.reachableInstances q.decl.name = .ok xs ∧ Budget (dispatched p [⟨q.decl.name,[]⟩]) p [⟨q.decl.name,[]⟩] xs :=
  source ok (fun _ m => by
    cases List.mem_singleton.mp m
    exact List.mem_filterMap.mpr ⟨q,declared,by simp [no_params]⟩)

theorem files (ok : Vive.Compiler.fromFiles snapshot configure = .ok p) (subset : roots ⊆ ordinary p) :
    ∃ xs, Discovered p roots xs := by
  obtain ⟨_,_,_,_,_,_,done⟩ := (Surface.admit_iff ..).mp ok
  exact source done subset

end ViveProofs.Cost.Specialization
