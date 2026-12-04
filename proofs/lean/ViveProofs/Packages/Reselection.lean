-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Workers

/-! A package that reuses its checked source bodies can promote any
    reached workers to roots, including private dependencies. Selection
    returns the original bodies in the order of the new call traversal. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core KeyLower
open Instances (concrete Needed inventory)

private def checkRoot (p : Checked) (n : String) (_ : Unit) : Result (ForInStep Unit) := do
  let proc ← p.procedure n
  unless proc.decl.params.isEmpty do throw s!"'{n}' requires concrete type arguments"
  return .yield ()

private theorem checkRoots (p : Checked) (roots : List String) :
    forIn roots () (checkRoot p) = .ok () ↔ ∀ n ∈ roots, ∃ q, p.procedure n = .ok q ∧ q.decl.params = [] := by
  induction roots with
  | nil => simp [pure,Except.pure]
  | cons n ns ih =>
    rw [List.forIn_cons,List.forall_mem_cons,←ih]
    cases e : p.procedure n with
    | error _ => simp [checkRoot,e,bind,Except.bind]
    | ok q =>
      cases h : q.decl.params <;> simp [checkRoot,e,h,bind,Except.bind,pure,Except.pure]

theorem root_parameters {p : Checked} (run : p.specializeRoots roots imageLayout = .ok pair) (member : n ∈ roots) :
    ∃ q, p.procedure n = .ok q ∧ q.decl.params = [] := by
  cases roots with
  | nil => cases member
  | cons root rs =>
    obtain ⟨⟨⟩,ready,_⟩ := Result.bind_ok run
    exact (checkRoots p _).mp ready n member

def Ready (p : Checked) (i : ProcInstance) :=
  i.types = [] ∧ ∃ q, p.procedure i.name = .ok q ∧ reusableBody p q ∧ q.allReachable = .ok true

theorem search {p : Checked} (ran : p.specializeRoots roots imageLayout = .ok (g,[])) :
    sourceGraph? p (inventory g []) = .ok (some g) := by
  cases roots with
  | nil => cases ran; rfl
  | cons n ns =>
    obtain ⟨all,found,keep⟩ := Instances.reuse_of_unnamed ran
    rw [Instances.specialized ran] at found
    cases Except.ok.inj found
    exact keep

theorem ready {p : Checked} (ran : p.specializeRoots roots imageLayout = .ok (g,[]))
    (need : Needed p (roots.map concrete) i) : Ready p i := by
  obtain ⟨_,mapped,plain,live⟩ := sourceGraphWith_results (search ran)
  have m := ((Instances.native ran).needed _).mpr need
  obtain ⟨q,found⟩ := mapM_exists.mp ⟨_,mapped⟩ _ m
  exact ⟨plain _ m,q,found,live q ((mapM_iff mapped).mpr ⟨i,m,found⟩)⟩

theorem reuse {p : Checked} (chosen : p.instancesFrom (roots.map concrete) = .ok all)
    (ok : ∀ i ∈ all, Ready p i) :
    ∃ g, p.specializeRoots roots imageLayout = .ok (g,[]) := by
  cases roots with
  | nil => exact ⟨_,rfl⟩
  | cons n ns =>
    have first := (checkRoots p (n::ns)).mpr (by
      intro e m
      have hit := (Instances.covers chosen).roots _ (List.mem_map.mpr ⟨e,m,rfl⟩)
      obtain ⟨_,q,found,pass,_⟩ := ok _ hit
      exact ⟨q,found,reusable_parameters pass⟩)
    have gets : ∀ i ∈ all, ∃ q, p.procedure i.name = .ok q :=
      fun i m => (ok i m).2.imp fun _ h => h.1
    obtain ⟨qs,mapped⟩ := mapM_exists.mpr gets
    have second : sourceGraph? p all = .ok (some {p with procs := qs}) := by
      apply sourceGraphWith_of_results mapped (fun i m => (ok i m).1)
      intro q h
      obtain ⟨i,m,found⟩ := (mapM_iff mapped).mp h
      obtain ⟨_,u,use_,pass⟩ := ok i m
      cases Except.ok.inj (use_.symm.trans found)
      exact pass
    refine ⟨{p with procs := qs},?_⟩
    change (forIn (n::ns) () (checkRoot p) >>= _) = _
    rw [first]
    change (p.instancesFrom ((n::ns).map concrete) >>= _) = _
    rw [chosen]
    change (sourceGraph? p all >>= _) = _
    rw [second]
    rfl

theorem reuse_iff (p : Checked) (roots : List String) :
    (∃ g, p.specializeRoots roots imageLayout = .ok (g,[])) ↔
      (∃ allowed, Instances.Covers p (roots.map concrete) allowed) ∧
      ∀ i, Needed p (roots.map concrete) i → Ready p i := by
  constructor
  · rintro ⟨g,ran⟩
    exact ⟨⟨_,(Instances.native ran).resolved⟩,fun _ need => ready ran need⟩
  · rintro ⟨admit,ok⟩
    obtain ⟨xs,chosen⟩ := Instances.admits.mpr admit
    exact reuse chosen (fun i m => ok i (((Instances.instances_exact chosen).2 _).mp m))

theorem original {p : Checked} (ran : p.specializeRoots roots imageLayout = .ok (g,[])) :
    b ∈ g.procs ↔ Needed p (roots.map concrete) (concrete b.decl.name) ∧ p.procedure b.decl.name = .ok b := by
  obtain ⟨_,mapped,empty,_⟩ := sourceGraphWith_results (search ran)
  rw [mapM_iff mapped,←(Instances.native ran).needed]
  constructor
  · rintro ⟨⟨n,ts⟩,hit,found⟩
    have key := Instances.procedure_name found
    have plain : ts = [] := empty _ hit
    exact ⟨by simpa [plain,key,concrete] using hit,key ▸ found⟩
  · exact fun h => ⟨_,h⟩

/-- Source selection on a reused graph accepts every sequence of
    its concrete anchors. Each resulting source worker is identical
    to the worker initially selected under that name. -/
theorem project {p : Checked} (ran : p.specializeRoots roots imageLayout = .ok (g,[]))
    (anchored : ∀ n ∈ wanted, Needed p (roots.map concrete) (concrete n)) :
    ∃ k, p.specializeRoots wanted imageLayout = .ok (k,[]) ∧ k = {g with procs := k.procs} ∧ k.procs ⊆ g.procs := by
  have keys := (Instances.native ran).needed
  have sub : wanted.map concrete ⊆ inventory g [] := by
    intro _ hit
    obtain ⟨n,m,rfl⟩ := List.mem_map.mp hit
    exact (keys _).mpr (anchored _ m)
  obtain ⟨ys,searched,picked⟩ := Instances.reselect (Instances.specialized ran) sub
  obtain ⟨k,h⟩ := reuse searched (fun i m => ready ran ((keys _).mp (picked m)))
  refine ⟨k,h,?_,?_⟩
  · rw [(sourceGraphWith_results (search ran)).1]
    exact (sourceGraphWith_results (search h)).1
  intro q m
  obtain ⟨need,get⟩ := (original h).mp m
  exact (original ran).mpr ⟨(keys _).mp (picked (((Instances.instances_exact searched).2 _).mpr need)),get⟩

end ViveProofs.Packages.Reselection
