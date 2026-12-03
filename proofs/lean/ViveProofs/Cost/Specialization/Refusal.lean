-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Specialization
import ViveProofs.Cost.Worklist.Attempt
import ViveProofs.Diagnostics.Ordered

/-! A native instance query can fail while resolving an entry or
    dispatching a call. The same inventory bounds work through the exact
    failing context, even when later roots would also fail. -/
namespace ViveProofs.Cost.Specialization

open Vive.Core Vive.Analysis.Reachable
open Packages.Instances (Needed targets targets_iff same_targets instances_eq)

abbrev Reader := ProcInstance → Result (List ProcInstance)

def Agrees (p : Checked) (read_ : Reader) := ∀ i xs, read_ i = .ok xs → targets p i = .ok xs

private theorem acquired (ok : Agrees p f) (path : Reach roots f x) : Needed p roots x := by
  induction path with
  | root h => exact .root h
  | step _ calls site ih => exact .call ih ((targets_iff (ok _ _ calls)).mp site)

private theorem comparison (valid : Agrees p f) (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ()) :
    ∃ xs, reachableFromRoots roots (withSinks f) = .ok xs ∧ ∀ i ∈ xs, Needed p roots i := by
  obtain ⟨allowed,known⟩ := finite_needed (roots := roots) keys growth
  have seed : roots ⊆ allowed := fun _ m => (known _).mpr (.root m)
  have edge i (m : i ∈ allowed) cs (from_ : f i = .ok cs) : cs ⊆ allowed :=
    fun _ child => (known _).mpr (.call ((known _).mp m) ((targets_iff (valid _ _ from_)).mp child))
  obtain ⟨xs,ran⟩ := sinks allowed seed edge
  exact ⟨xs,ran,fun i h => acquired valid (sinks_reach (((reachableFromRoots_exact ran).2.1 i).mp h))⟩

structure Report (p : Checked) (f : Reader) (roots tried : List ProcInstance) (out : Result (List ProcInstance))
    (w : Worklist.Work) : Prop where
  traversal : Worklist.Attempt f roots [] tried out w
  once : tried.Nodup
  required : ∀ i ∈ tried, Needed p roots i
  height : ∀ i ∈ tried, Vive.Core.TypeGrowth.depths i.types ≤ (inventory p roots).height
  exact_ : w.transfers = tried.length
  visits : w.transfers ≤ (inventory p roots).visits
  probes : w.probes ≤ (inventory p roots).probes
  pending : w.peak ≤ (inventory p roots).pending

theorem trace (valid : Agrees p f) (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ()) :
    ∃ order w, Report p f roots order (reachableFromRoots roots f) w := by
  obtain ⟨xs,ran,seen⟩ := comparison (roots := roots) valid keys growth
  have cost (i) (_ : i ∈ xs) : Worklist.degree (withSinks f) i ≤ outbound p i.name := by
    cases eq : f i with
    | error => simp [Worklist.degree,withSinks,eq,Except.toOption]
    | ok v =>
      have len := branching (same_targets.mp (valid _ _ eq))
      simp only [Worklist.degree,withSinks,eq,Except.toOption,Option.getD_some,len,Nat.le_refl]
  obtain ⟨unique,limit_,cap,w,paid,exact_,_,queries,peak⟩ := accounted keys growth ran seen cost
  obtain ⟨order,u,tr,pre,steps,vis,room⟩ := Worklist.attempted (ok := ran) paid
  have exp := tr.expansions
  exact ⟨order,u,tr,unique.sublist pre.sublist,fun i h => seen i (pre.subset h),fun i h => limit_ i (pre.subset h),
    by simpa using exp.1,by omega,by omega,by omega⟩

def Measured (p : Checked) (roots tried : List ProcInstance) (w : Worklist.Work) :=
  Report p (targets p) roots tried (p.instancesFrom roots) w

/-- Finite work for every requested root list, including missing names,
    unresolved receivers, and arguments that violate a method bound. -/
theorem measured {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ()) (roots) :
    ∃ tried w, Measured p roots tried w := by
  unfold Measured
  rw [instances_eq]
  exact trace (fun _ _ h => h) keys growth

theorem checked_attempt (done : check prog = .ok p) (roots) : ∃ tried w, Measured p roots tried w :=
  measured (source_keys done) (check_growth done) roots

theorem files_attempt (ok : Vive.Compiler.fromFiles snapshot configure = .ok p) (roots) : ∃ tried w, Measured p roots tried w := by
  obtain ⟨_,_,_,_,_,_,done⟩ := (Surface.admit_iff ..).mp ok
  exact checked_attempt done roots

def starts (p : Checked) (ordinary_ : Bool) :=
  if p.methods.isEmpty && !ordinary_ then [] else ordinary p

theorem starts_eq (p : Checked) (ordinary_) :
    p.methodInstances ordinary_ = reachableFromRoots (starts p ordinary_) p.methodCallees := by
  unfold Checked.methodInstances starts
  split
  · exact (result_of_scan .finish).symm
  · rfl

theorem method_attempt {p : Checked} (keys : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ()) (ordinary_) :
    ∃ tried w, Report p p.methodCallees (starts p ordinary_) tried (p.methodInstances ordinary_) w := by
  rw [starts_eq]
  exact trace (fun _ _ => same_targets.mpr) keys growth

/-- Position of the first rejected call within the concrete instance.
    The original reachable call sites are substituted with its arguments. -/
inductive Issue (p : Checked) (i : ProcInstance) : String → Prop
| name (absent : p.findProc? i.name = none) : Issue p i s!"unknown procedure '{i.name}'"
| selection (lookup : p.findProc? i.name = some q) (sites : q.callSites = .ok cs)
    (first : Diagnostics.FirstError p.selectMethod (ProcInstance.atSites cs (q.decl.params.zip i.types)) index msg) :
    Issue p i msg

theorem issue_iff {p : Checked} (growth : finiteNativeInstantiations p = .ok ()) :
    targets p i = .error msg ↔ Issue p i msg := by
  constructor
  · intro err
    cases h : p.findProc? i.name with
    | none =>
      rw [Packages.Instances.targets_missing h] at err
      cases Except.error.inj err
      exact .name h
    | some q =>
      obtain ⟨cs,got,_⟩ := Vive.Core.TypeGrowth.collected (Vive.Core.TypeGrowth.extracted growth).1 q (Vive.Core.TypeGrowth.owner h).1
      rw [Packages.Instances.targets_calls h got] at err
      obtain ⟨_,fail⟩ := (Diagnostics.list_error_iff ..).mp err
      exact .selection h got fail
  intro h
  cases h with
  | name no => exact Packages.Instances.targets_missing no
  | selection read_ sites first =>
    rw [Packages.Instances.targets_calls read_ sites]
    exact (Diagnostics.list_error_iff ..).mpr ⟨_,first⟩

def location (p : Checked) (i : ProcInstance) (why : String) :=
  (p.findProc? i.name).elim why fun q => s!"{q.decl.location}: {why}"

theorem located {p : Checked} (growth : finiteNativeInstantiations p = .ok ()) (i) :
    p.methodCallees i = (targets p i).mapError (location p i) := by
  cases h : p.findProc? i.name with
  | none =>
    rw [Packages.Instances.targets_missing h]
    simp only [Checked.methodCallees,h,Except.mapError,location,Option.elim]
    rfl
  | some q =>
    obtain ⟨_,got,_⟩ := Vive.Core.TypeGrowth.collected (Vive.Core.TypeGrowth.extracted growth).1 q (Vive.Core.TypeGrowth.owner h).1
    rw [Packages.Instances.located_calls h got]
    have eq : location p i = fun why => s!"{q.decl.location}: {why}" := by
      funext why
      simp only [location,h,Option.elim]
    rw [eq]

/-- The last inspected instance explains the exact diagnostic. Every
    preceding distinct instance has a fully successful list of calls. -/
theorem failed {p : Checked} (growth : finiteNativeInstantiations p = .ok ())
    (cost : Measured p roots order w) (err : p.instancesFrom roots = .error msg) :
    ∃ prior x, order = prior ++ [x] ∧ (∀ i ∈ prior, ∃ cs, targets p i = .ok cs) ∧ Issue p x msg := by
  have run := cost.traversal
  rw [err] at run
  obtain ⟨prior,x,eq,success,why⟩ := run.first
  exact ⟨prior,x,eq,success,(issue_iff growth).mp why⟩

theorem method_failure {p : Checked} (growth : finiteNativeInstantiations p = .ok ())
    (trace_ : Report p p.methodCallees roots order (.error msg) w) :
    ∃ prior x e, order = prior ++ [x] ∧ (∀ i ∈ prior, ∃ cs, targets p i = .ok cs) ∧ Issue p x e ∧ location p x e = msg := by
  obtain ⟨prior,x,eq,success,why⟩ := trace_.traversal.first
  rw [located growth] at why
  cases h : targets p x <;> rw [h] at why
  · refine ⟨prior,x,_,eq,?_,(issue_iff growth).mp h,Except.error.inj why⟩
    intro i m
    obtain ⟨cs,done⟩ := success i m
    exact ⟨cs,same_targets.mpr done⟩
  · contradiction

end ViveProofs.Cost.Specialization
