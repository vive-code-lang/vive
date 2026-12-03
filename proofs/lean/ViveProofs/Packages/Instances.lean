-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation
import Vive.Core.Instantiation.ReachProof
import Vive.Core.Typing.Contracts

/-! VC-012/017. A host supplies roots, potentially from several exports.
    Each instance visits the feasible instructions of its original body.
    A call substitutes the caller's type arguments before method selection.
    An opaque worker contributes its declared callback. -/
namespace ViveProofs.Packages.Instances
open Vive.Core Vive.Analysis.Reachable

def Requested (p : Checked) (src req : ProcInstance) : Prop :=
  ∃ q, p.findProc? src.name = some q ∧ ∃ n ts, q.Invokes n ts ∧
    req = ProcInstance.ofCall n ts (q.decl.params.zip src.types)

def Edge (p : Checked) (src dst : ProcInstance) : Prop :=
  ∃ req, Requested p src req ∧ p.selectMethod req = .ok dst

inductive Needed (p : Checked) (roots : List ProcInstance) : ProcInstance → Prop where
  | root (member : i ∈ roots) : Needed p roots i
  | call (parent : Needed p roots i) (edge : Edge p i j) : Needed p roots j

/-- The source worker exists. All feasible branches target an instruction
    and every concrete invocation has a selected implementation. -/
def Resolved (p : Checked) (src : ProcInstance) : Prop :=
  (∃ proc, p.findProc? src.name = some proc ∧
    (proc.LocalBody → ∀ pc, ProcFlow.Visited proc.code pc → pc < proc.code.size)) ∧
  ∀ req, Requested p src req → ∃ dst, p.selectMethod req = .ok dst

/-- A finite closed set of successfully resolved instances. -/
structure Covers (p : Checked) (roots allowed : List ProcInstance) : Prop where
  roots : ∀ i ∈ roots, i ∈ allowed
  resolved : ∀ i ∈ allowed, Resolved p i
  closed : ∀ i ∈ allowed, ∀ j, Edge p i j → j ∈ allowed

private def requests (p : Checked) (i : ProcInstance) : Result (List ProcInstance) := do
  let q ← p.procedure i.name
  q.calleesAt i.types

private def targets (p : Checked) (i : ProcInstance) : Result (List ProcInstance) :=
  requests p i >>= p.selectCallees

private theorem lookup {p : Checked} : p.procedure n = .ok q ↔ p.findProc? n = some q := by
  unfold Checked.procedure
  cases p.findProc? n <;> simp

private theorem requests_iff (ran : requests p i = .ok xs) :
    x ∈ xs ↔ Requested p i x := by
  obtain ⟨q,found,read⟩ := Result.bind_ok ran
  rw [lookup] at found
  simp only [Requested,found,Option.some.injEq,exists_eq_left']
  exact CheckedProc.calleesAt_iff read

private theorem selection {p : Checked} (xs : List ProcInstance) :
    p.selectCallees xs = xs.mapM p.selectMethod := by
  unfold Checked.selectCallees
  split
  · rename_i nil
    have empty := List.isEmpty_iff.mp nil
    have self (i : ProcInstance) : p.selectMethod i = .ok i := by
      simp [Checked.selectMethod,MethodTable.select,empty,Checked.checkMethodBounds,
        bind,Except.bind,pure,Except.pure]
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [List.mapM_cons,self,←ih,pure,Except.pure,bind,Except.bind]
  · rfl

private theorem map_iff {f : α → Result β} {xs : List α} {ys : List β} (ran : xs.mapM f = .ok ys) :
    y ∈ ys ↔ ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ran; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨v,first,rest⟩ := Result.bind_ok ran
    obtain ⟨vs,more,done⟩ := Result.bind_ok rest
    cases done
    simp [ih more,first,eq_comm,or_and_right,exists_or]

private theorem map_exists {f : α → Result β} {xs : List α} :
    (∃ ys, xs.mapM f = .ok ys) ↔ ∀ x ∈ xs, ∃ y, f x = .ok y := by
  induction xs with
  | nil => simp [pure,Except.pure]
  | cons x xs ih =>
    rw [List.forall_mem_cons,←ih,List.mapM_cons]
    cases f x <;> cases xs.mapM f <;> simp [bind,Except.bind,pure,Except.pure]

private theorem targets_iff (ran : targets p i = .ok cs) :
    j ∈ cs ↔ Edge p i j := by
  obtain ⟨_,req,selected⟩ := Result.bind_ok ran
  rw [selection] at selected
  rw [map_iff selected]
  simp only [requests_iff req,Edge]

private theorem targets_ok : (∃ cs, targets p i = .ok cs) ↔ Resolved p i := by
  constructor
  · rintro ⟨_,got⟩
    obtain ⟨_,req,selected⟩ := Result.bind_ok got
    rw [selection] at selected
    obtain ⟨q,found,sites⟩ := Result.bind_ok req
    obtain ⟨calls,env,_⟩ := Result.bind_ok sites
    have ready := (CheckedProc.callSites_ok_iff q).mp (by rw [env]; rfl)
    exact ⟨⟨q,lookup.mp found,ready⟩,fun x h => map_exists.mp ⟨_,selected⟩ x ((requests_iff req).mpr h)⟩
  · rintro ⟨⟨q,found,ready⟩,allowed⟩
    have sites : ∃ xs, requests p i = .ok xs := by
      have ok := (CheckedProc.callSites_ok_iff q).mpr ready
      cases calls : q.callSites
      · rw [calls] at ok; contradiction
      · simp [requests,lookup.mpr found,CheckedProc.calleesAt,calls,bind,Except.bind,pure,Except.pure]
    obtain ⟨xs,req⟩ := sites
    obtain ⟨cs,selected⟩ := map_exists.mpr (fun x h => allowed x ((requests_iff req).mp h))
    exact ⟨cs,by simp [targets,req,selection,selected,bind,Except.bind]⟩

private theorem instances_eq {p : Checked} :
    p.instancesFrom roots = reachableFromRoots roots (targets p) := by
  unfold Checked.instancesFrom
  apply congrArg (reachableFromRoots roots)
  funext i
  simp only [Typing.Contracts.indexed,targets,requests,Checked.procedure]
  cases p.findProc? i.name <;> rfl

variable {p : Checked} {roots : List ProcInstance}

theorem covers (chosen : p.instancesFrom roots = .ok xs) : Covers p roots xs := by
  obtain ⟨_,exact_,edges⟩ := reachableFromRoots_exact (instances_eq.symm.trans chosen)
  refine ⟨fun i hi => (exact_ i).mpr (.root hi),?_,?_⟩
  · intro i hi
    obtain ⟨cs,hit,_⟩ := edges i hi
    exact targets_ok.mp ⟨cs,hit⟩
  · intro i hi j call
    obtain ⟨_,hit,sub⟩ := edges i hi
    exact sub _ ((targets_iff hit).mpr call)

/-- The traversal succeeds exactly when the chosen roots admit a finite
    closed selection. Every member must resolve its own calls and bounds. -/
theorem admits : (∃ chosen, p.instancesFrom roots = .ok chosen) ↔ ∃ allowed, Covers p roots allowed := by
  constructor
  · rintro ⟨xs,ok⟩; exact ⟨xs,covers ok⟩
  · rintro ⟨xs,base,ready,closed⟩
    rw [instances_eq,admits_iff_finite_solution]
    refine ⟨xs,base,?_⟩
    intro i hi
    obtain ⟨cs,hit⟩ := targets_ok.mpr (ready i hi)
    exact ⟨cs,hit,fun j mem => closed i hi j ((targets_iff hit).mp mem)⟩

theorem Covers.needed (available : Covers p roots allowed) (req : Needed p roots i) : i ∈ allowed := by
  induction req with
  | root mem => exact available.roots _ mem
  | call _ edge ih => exact available.closed _ ih _ edge

/-- Each requested instance occurs once. Unreachable declarations and
    unselected method alternatives contribute no instance. -/
theorem instances_exact (chosen : p.instancesFrom roots = .ok xs) :
    xs.Nodup ∧ ∀ i, i ∈ xs ↔ Needed p roots i := by
  obtain ⟨distinct,exact_,_⟩ := reachableFromRoots_exact (instances_eq.symm.trans chosen)
  refine ⟨distinct,fun i => ⟨?_, (covers chosen).needed⟩⟩
  intro mem
  have h := (exact_ i).mp mem
  clear mem
  induction h with
  | root hit => exact .root hit
  | step _ target child ih => exact .call ih ((targets_iff target).mp child)

theorem Needed.widen (more : left ⊆ right) (path : Needed p left i) : Needed p right i := by
  induction path with
  | root member => exact .root (more member)
  | call _ e ih => exact .call ih e

/-- Restricting an admitted package to fewer roots always succeeds. -/
theorem subset (more : small ⊆ roots) (full : p.instancesFrom roots = .ok xs) :
    ∃ ys, p.instancesFrom small = .ok ys ∧ ys ⊆ xs := by
  have c := covers full
  obtain ⟨ys,ok⟩ := admits.mpr ⟨xs,fun i hi => c.roots i (more hi),c.resolved,c.closed⟩
  exact ⟨ys,ok,fun {_} hi => c.needed (Needed.widen more (((instances_exact ok).2 _).mp hi))⟩

theorem needed_append : Needed p (left ++ right) i ↔ Needed p left i ∨ Needed p right i := by
  constructor
  · intro h
    induction h with
    | root hit => exact (List.mem_append.mp hit).imp .root .root
    | call _ e ih => exact ih.imp (fun h => .call h e) (fun h => .call h e)
  · exact fun h => h.elim (Needed.widen (fun {_} hi => List.mem_append_left _ hi))
      (Needed.widen (fun {_} hi => List.mem_append_right _ hi))

/-- Joint specialization visits exactly the union of the instances
    needed by each group, with duplicates removed. -/
theorem combined (a : p.instancesFrom left = .ok xs) (b : p.instancesFrom right = .ok ys) :
    ∃ zs, p.instancesFrom (left ++ right) = .ok zs ∧ zs.Nodup ∧ ∀ i, i ∈ zs ↔ i ∈ xs ∨ i ∈ ys := by
  have l := covers a
  have r := covers b
  have jointly : Covers p (left ++ right) (xs ++ ys) :=
    ⟨fun _ hi => List.mem_append.mpr ((List.mem_append.mp hi).imp (l.roots _) (r.roots _)),
     fun _ hi => (List.mem_append.mp hi).elim (l.resolved _) (r.resolved _),
     fun _ hi j e => List.mem_append.mpr
       ((List.mem_append.mp hi).imp (fun x => l.closed _ x j e) (fun y => r.closed _ y j e))⟩
  obtain ⟨zs,selected⟩ := admits.mpr ⟨_,jointly⟩
  obtain ⟨distinct,exact_⟩ := instances_exact selected
  exact ⟨zs,selected,distinct,fun i => by rw [exact_,needed_append,(instances_exact a).2,(instances_exact b).2]⟩

private theorem map_agree {f g : α → Result β} {as : List α} {bs : List β}
    (ran : as.mapM f = .ok bs) (same : ∀ x y, f x = .ok y → y ∈ bs → g x = .ok y) :
    as.mapM g = .ok bs := by
  induction as generalizing bs with
  | nil => exact ran
  | cons x xs ih =>
    rw [List.mapM_cons] at ran ⊢
    obtain ⟨y,first,next⟩ := Result.bind_ok ran
    obtain ⟨ys,more,done⟩ := Result.bind_ok next
    cases done
    have head := same x y first List.mem_cons_self
    have tail := ih more (fun a b got used => same a b got (List.mem_cons_of_mem _ used))
    simp [head,tail,bind,Except.bind,pure,Except.pure]

private theorem replay {f g : ProcInstance → Result (List ProcInstance)} {all : List ProcInstance}
    (h : Scan f todo seen xs) (mem : todo ⊆ all)
    (edges : ∀ x ∈ all, ∀ ys, f x = .ok ys → g x = .ok ys ∧ ys ⊆ all) : Scan g todo seen xs := by
  induction h with
  | finish => exact .finish
  | skip found _ ih => exact .skip found (ih (fun {_} m => mem (List.mem_cons_of_mem _ m)))
  | visit fresh next _ ih =>
    obtain ⟨found,children⟩ := edges _ (mem List.mem_cons_self) _ next
    exact .visit fresh found (ih fun {_} m =>
      (List.mem_append.mp m).elim (fun k => children k) (fun k => mem (List.mem_cons_of_mem _ k)))

/-- A pruned graph can use the same selection if it keeps each needed
    worker's calls and the resolutions of all needed instances. -/
theorem transport {p q : Checked} (ran : p.instancesFrom roots = .ok xs)
    (sites : ∀ i ∈ xs, ∃ a b, p.procedure i.name = .ok a ∧ q.procedure i.name = .ok b ∧
      a.calleesAt i.types = b.calleesAt i.types)
    (picked : ∀ x y, p.selectMethod x = .ok y → y ∈ xs → q.selectMethod x = .ok y) :
    q.instancesFrom roots = .ok xs := by
  have c := covers ran
  rw [instances_eq] at ran ⊢
  apply result_of_scan
  apply replay (all := xs) (reachableFromRoots_scan ran) (fun {_} h => c.roots _ h)
  intro i mem ys hit
  have sub : ys ⊆ xs := fun {_} h => c.closed i mem _ ((targets_iff hit).mp h)
  refine ⟨?_,sub⟩
  obtain ⟨a,b,left,right,eq⟩ := sites i mem
  have alike : requests p i = requests q i := by simp only [requests,left,right,bind,Except.bind,eq]
  obtain ⟨_,found,more⟩ := Result.bind_ok hit
  rw [selection] at more
  have calls := map_agree more fun x y done h => picked x y done (sub h)
  simp only [targets,←alike,found,bind,Except.bind,selection,calls]

end ViveProofs.Packages.Instances
